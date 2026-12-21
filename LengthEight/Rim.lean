import LengthEight.Arcs
open List
namespace Overlap.Stars
variable {T : List Account} {a b : Account} {L : Bag} {h : W} {p : Nat}

variable {tax : W → Nat}

def value (tax : W → Nat) (a : Account) := 13*a.word.length+6*a.cost + tax a.word

theorem value_sum (T : List Account) : total (value tax) T = 13*letters T + 6*total Account.cost T + pay tax (T.map Account.word) := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    simp only [letters,total,pay,map_cons,sum_cons] at ih ⊢
    unfold value at *;omega

def Around (tax : W → Nat) (g : Account → Nat) (p : Nat) (a b : Account) :=
  350 + 26*g a ≤ value tax a + value tax b + 26*g b ∧
  350 + 26*g b ≤ value tax a + value tax b + 26*(p+g a)

theorem chain {g : Account → Nat} (r : (a::T).Pairwise (Around tax g p)) :
    ∃ z ∈ a::T, 350*T.length + value tax a + value tax z + 26*g a ≤
      2*total (value tax) (a::T) + 26*g z := by
  induction T generalizing a with
  | nil => exact ⟨a,mem_cons_self ..,by simp [total];omega⟩
  | cons b T ih =>
    obtain ⟨x,y⟩ := pairwise_cons.mp r
    obtain ⟨z,m,u⟩ := ih y
    have := (x b (mem_cons_self ..)).1
    refine ⟨z,mem_cons_of_mem _ m,?_⟩
    simp only [total,length_cons,map_cons,sum_cons] at u ⊢
    omega

theorem circle_sum {g : Account → Nat} (r : T.Pairwise (Around tax g p)) (hp : 6 ≤ p)
    (ok : ∀ a ∈ T, 8 ≤ a.word.length) : Paid T (13*p + pay tax (T.map Account.word)) := by
  match T with
  | [] => simp [Paid,pay]
  | [a] =>
    have := ok a (by simp)
    simp [Paid,letters,total,pay];omega
  | a::b::T =>
    obtain ⟨x,y⟩ := pairwise_cons.mp r
    obtain ⟨z,m,u⟩ := chain y
    have f := (x b (mem_cons_self ..)).1
    have k := (x z m).2
    rw [value_sum] at u
    unfold Paid
    simp only [letters,total,pay,length_cons,map_cons,sum_cons] at u ⊢
    unfold value at *
    omega

def Allows (tax : W → Nat) (x y : W) (d : Nat) :=
  Crowded (min (x.length-7) (y.length-7)) (max (x.length-7) (y.length-7)) d →
    25 ≤ tax x + tax y

def Rim (tax : W → Nat) (h : W) (L : Bag) :=
  13 ≤ h.length ∧ ClosedAt 7 h ∧
  ∃ f : W → Nat, (∀ w ∈ L, 8 ≤ w.length ∧ w.length ≤ 13 ∧ ClosedAt 7 w ∧
      Spot h w (f w) ∧ f w < h.length-7) ∧
    ∀ x ∈ L, ∀ y ∈ L, x ≠ y → f x ≤ f y →
      Allows tax x y (f y-f x) ∧
      Allows tax y x (h.length-7+f x-f y)

theorem apart_symm : ∀ {a b}, Apart a b → Apart b a :=
  fun {_ _} d e m n => d e n m

set_option maxHeartbeats 800000 in
theorem rim_leaves (r : Rim tax h (T.map Account.word)) (c : Clean 7 (T.map Account.word))
    (u : T.Pairwise Safe) : Paid T (13*(h.length-7)+pay tax (T.map Account.word)) := by
  obtain ⟨len,cl,f,mem,free⟩ := r
  let g := fun a : Account => f a.word
  let le := fun a b : Account => decide (g a ≤ g b)
  let S := T.mergeSort le
  have pr : S.Perm T := mergeSort_perm ..
  have order : S.Pairwise (fun a b => le a b = true) :=
    pairwise_mergeSort (by simp [le];intros;omega) (by simp [le];intros;omega) _
  have sub : ∀ a ∈ S, a.word ∈ T.map Account.word :=
    fun _ m => mem_map_of_mem (pr.mem_iff.mp m)
  rw [←pay_perm (f:=tax) (pr.map Account.word)]
  apply Paid.perm _ pr
  apply circle_sum (tax:=tax) (g:=g) _ (by omega) (fun a m => (mem _ (sub a m)).1)
  have t := (pr.pairwise_iff Safe.symm).mpr u
  have v := (pr.pairwise_iff apart_symm).mpr (apart_of_clean c)
  apply Pairwise.imp_of_mem _ (together order (together t v))
  intro a b ma mb z
  obtain ⟨ord,sf,di⟩ := z
  have eq : f a.word ≤ f b.word := of_decide_eq_true ord
  obtain ⟨la,ua,ca,xa,ia⟩ := mem _ (sub _ ma)
  obtain ⟨lb,ub,cb,xb,ib⟩ := mem _ (sub _ mb)
  have ne : a.word ≠ b.word := by
    intro e
    obtain ⟨w,j⟩ := win_ne (show 7 < a.word.length by omega)
    exact di _ j (e ▸ j)
  obtain ⟨ab,ba⟩ := free _ (sub _ ma) _ (sub _ mb) ne eq
  have ea : a.word.length = a.word.length-7+7 := by omega
  have eb : b.word.length = b.word.length-7+7 := by omega
  have y : Spot h b.word (f a.word + (f b.word-f a.word)) := by
    rwa [Nat.add_sub_cancel' eq]
  have first := taxed_arc ca cb ea eb (by omega) (by omega) (by omega) (by omega) xa y sf di ab
  have e : h.length = h.length-7+7 := by omega
  have zero := moved cl e xb 0
  simp [slide] at zero
  have last := moved cl e xa (h.length-7)
  rw [slide,ite_eq_left_iff.mpr (fun e => (e ia).elim),show h.length-7 + f a.word =
      f b.word + (h.length-7+f a.word-f b.word) by omega] at last
  have second := taxed_arc cb ca eb ea (by omega) (by omega) (by omega) (by omega) zero last
    sf.symm (apart_symm di) ba
  unfold Around value g
  omega

theorem rim_cost (r : Rim tax h L) (n : Clean 7 (h::L))
    (e : T.map Account.word = h::L) (u : T.Pairwise Safe) : Paid T (84+pay tax L) := by
  cases T with
  | nil => contradiction
  | cons a T =>
    obtain ⟨rfl,rfl⟩ := cons.inj e
    unfold Clean at n
    rw [flatMap_cons,nodup_append] at n
    have z := rim_leaves r n.2.1 (pairwise_cons.mp u).2
    have := r.1
    simp only [Paid,letters,total,map_cons,sum_cons,length_cons] at z ⊢
    omega
end Overlap.Stars
