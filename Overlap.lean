import Overlap.Ceiling
import Overlap.Play
import Overlap.Unique
open List
namespace Overlap

def Witness (k n opt greedy : Nat) :=
  ∃ (inputs : Bag) (best result : W),
    inputs.Nodup ∧ inputs.length = n ∧ (∀ w ∈ inputs, w.length = k) ∧
    Covers inputs best ∧ (∀ v, Covers inputs v → best.length ≤ v.length) ∧
    best.length = opt ∧ Run inputs [best] ∧ Run inputs [result] ∧ Covers inputs result ∧ result.length = greedy

theorem preserved {L R : Bag} {w : W} (h : Run L R) (c : Covers R w) : Covers L w := by
  induction h with
  | reorder p => exact fun x m => c x (p.mem_iff.mp m)
  | trans _ _ f g => exact f (g c)
  | join x v y l _ =>
    intro a m
    have t := c _ (mem_cons_self ..)
    rcases mem_cons.mp m with rfl|m
    · exact infix_append_left.trans t
    rcases mem_cons.mp m with rfl|m
    · rw [append_assoc] at t
      exact infix_append_right.trans t
    exact c _ (mem_cons_of_mem _ m)

theorem uniform_sum {f : Nat → W} {n : Nat} (l : List Nat) (h : ∀ i, (f i).length = n) :
    (l.map f).flatten.length = l.length * n := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih,h,Nat.add_mul,Nat.add_comm]

/-- Exact lengths, legality and optimality for every positive number of blocks. -/
theorem family (d t r : Nat) (hr : 0 < r) :
    Witness (K d t+1) (r*N d t) (r*N d t+K d t) (r*(2*N d t+(d+1))) := by
  let ids := range r
  let out := (ids.map (Bad d t)).flatten
  let inputs := windows (K d t) (Master d t ids)
  have h : ids.Nodup := nodup_range
  have p := master_perm (d:=d) (t:=t) ids
  have c := clean_live (d:=d) (t:=t) h
  have a : inputs.Nodup := p.nodup_iff.mpr c
  have b : (Master d t ids).length = r*N d t + K d t := by
    rw [Master,length_append,lenH,uniform_sum ids (lenGood d t),length_range,Nat.add_comm]
  have n : inputs.length = r*N d t := by rw [size,b,Nat.add_sub_cancel]
  have ne : inputs ≠ [] := length_pos_iff.mp (n.symm ▸ Nat.mul_pos hr (by unfold N;omega))
  obtain ⟨cv,lb⟩ := min_length (Perm.refl _) a ne
  have long : ∀ w ∈ Live d t ids, K d t < w.length := by
    intro w m
    obtain ⟨i,_,mw⟩ := mem_flatMap.mp m
    simp [Pieces] at mw
    rcases mw with rfl|rfl <;> simp <;> omega
  have run : Run inputs [out] := by
    have f := phase_all (L:=[]) long (by simpa using c)
    have g := play (d:=d) (t:=t) (ids:=ids) (prev:=[]) (by simpa using h)
    simp only [append_nil,map_nil] at f g
    have z := finish (sep_bad (d:=d) (t:=t) h) (by simp [ids];omega)
    exact .trans (.reorder p) (.trans f (.trans g z))
  have optimalPlay : Run inputs [Master d t ids] := by
    have q := phase_all (R:=[Master d t ids]) (K:=K d t) (L:=[])
    simp only [append_nil,mem_singleton,forall_eq,flatMap_cons,flatMap_nil] at q
    apply q
    · rw [b]; have := Nat.mul_pos hr (show 0 < N d t by unfold N;omega);omega
    · simpa [Clean] using a
  refine ⟨inputs,Master d t ids,out,a,n,fun _ m => (win_iff.mp m).1,cv,lb,b,optimalPlay,run,
    preserved run ?_,?_⟩
  · intro x m
    rw [mem_singleton.mp m]
    exact infix_refl _
  · unfold out
    rw [uniform_sum ids (lenBad d t),length_range]

/-- Every length at least eight admits strict factor-two failures. -/
theorem every_length (k : Nat) (hk : 8 ≤ k) :
    ∃ n opt greedy, Witness k n opt greedy ∧ 2*opt < greedy := by
  let t := k-8
  let r := 2*(K 0 t) + 1
  have a := family 0 t r (by unfold r;omega)
  rw [show K 0 t + 1 = k by unfold K t;omega] at a
  refine ⟨_,_,_,a,?_⟩
  rw [Nat.mul_add r,Nat.mul_one,Nat.mul_left_comm r 2]
  unfold r;omega

theorem eight : Witness 8 180 187 375 := family 0 0 15 (by decide)
theorem nine : Witness 9 238 246 493 := family 0 1 17 (by decide)

/-- The worst-case ratio is at least A/B. The comparison is expressed
    using natural numbers so that no analysis library is needed. -/
def Lower (k A B : Nat) :=
  ∀ p q : Nat, 0 < q → p*B < q*A →
    ∃ n opt greedy, Witness k n opt greedy ∧ 0 < opt ∧ p*opt < q*greedy

theorem ratio (d t : Nat) : Lower (K d t+1) (2*N d t+(d+1)) (N d t) := by
  intro p q _ h
  let r := p*K d t + 1
  have pos : 0 < r := by unfold r;omega
  refine ⟨_,_,_,family d t r pos,?_,?_⟩
  · have := Nat.mul_pos pos (show 0 < N d t by unfold N;omega)
    omega
  · have e := Nat.mul_le_mul_left r (show p*N d t+1 ≤ q*(2*N d t+(d+1)) from h)
    rw [Nat.mul_add r (p*_ ) 1,Nat.mul_one] at e
    rw [Nat.mul_add p,Nat.mul_left_comm p r,Nat.mul_left_comm q r]
    unfold r at *;omega

theorem bound8 : Lower 8 25 12 := ratio 0 0
theorem bound9 : Lower 9 29 14 := ratio 0 1

/-- With padding at most three the excess is uniformly at least 1/18. -/
theorem uniform_gap (k : Nat) (hk : 8 ≤ k) : Lower k 37 18 := by
  let d := (k-8)/4
  let t := (k-8)%4
  have e : K d t+1 = k := by unfold K d t;omega
  rw [←e]
  intro p q hq h
  apply ratio d t p q hq
  have a : N d t ≤ 18 * (d+1) := by unfold N t;omega
  have b := Nat.mul_lt_mul_of_pos_right h (show 0 < N d t by unfold N;omega)
  have c := Nat.mul_le_mul_left q a
  rw [Nat.mul_comm p 18,Nat.mul_comm q 37,Nat.mul_assoc,Nat.mul_assoc 37] at b
  rw [Nat.mul_left_comm] at c
  rw [Nat.mul_add q,Nat.mul_left_comm q 2]
  omega

end Overlap
#print axioms Overlap.uniform_gap
#print axioms Overlap.ratio
#print axioms Overlap.bound8
#print axioms Overlap.bound9
#print axioms Overlap.family
#print axioms Overlap.every_length
#print axioms Overlap.eight
#print axioms Overlap.nine
#print axioms Overlap.forced_overlap
#print axioms Overlap.sharp
#print axioms Overlap.realizes
#print axioms Overlap.ceiling
#print axioms Overlap.ceiling8
#print axioms Overlap.ceiling9
