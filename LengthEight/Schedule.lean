import LengthEight.Rebate
open List
namespace Overlap.Stars.Passage
open Exchange
variable {I L : Bag} {T : List Account} {x y opt g : W} {d : Int} {K : Nat}
  {tax offset : W → Nat} {F : W → Nat}
set_option maxHeartbeats 1200000

theorem distinct (r : Ready I L) : L.Nodup := by
  have s := r.2
  have l := r.1.1
  clear r
  induction L with
  | nil => simp
  | cons w L ih =>
    obtain ⟨a,b⟩ := pairwise_cons.mp s
    refine nodup_cons.mpr ⟨?_,ih b (fun _ m => l _ (mem_cons_of_mem _ m))⟩
    intro i
    have := (a w i).1 w (suffix_refl _) (prefix_refl _)
    have := l _ (mem_cons_self ..)
    omega

theorem settle (U : List Account) (extra : W → Nat) (f : Sign) {limit : Nat} (b : Lift25 limit F)
    (l : ∀ a ∈ T, 7 < a.word.length)
    (t : ∀ a ∈ T, first a.word ≠ lastV a.word →
      25*a.word.length + (initialPrice a.word - inP U a) ≤ mass25 F a.word + 175 + (finalPrice a.word + outP U a) + extra a.word) :
    12*(letters T : Int) + bank f (core T) ≤
      (pay (mass25 F) (T.map Account.word) : Int) + bank f T + need (core T) + pay extra (T.map Account.word) := by
  induction T with
  | nil => simp [letters,bank,core,need,pay,total]
  | cons a T ih =>
    have k := ih (fun _ m => l _ (mem_cons_of_mem _ m)) (fun _ m => t _ (mem_cons_of_mem _ m))
    have i := l _ (mem_cons_self ..)
    by_cases e : first a.word = lastV a.word
    · have z := telescope25 b (Nat.le_of_lt i)
      rw [e] at z
      have h : (looped ∘ Account.word) a = true := by simp [looped,e]
      simp only [core,filter_cons_of_pos h,need,letters,bank,pay,total,length_cons,map_cons,sum_cons] at k ⊢
      omega
    have h : ¬(looped ∘ Account.word) a = true := by simp [looped,e]
    have v := t _ (mem_cons_self ..) e
    have := costP U a f
    have := initial_cap U a
    have z : 175 + finalPrice a.word ≤ 13*a.word.length + initialPrice a.word := by
      unfold initialPrice finalPrice;omega
    simp only [core,filter_cons_of_neg h,need,letters,bank,pay,total,map_cons,sum_cons] at k ⊢
    omega

def toll (x y : W) (k : Nat) := 175 + finalPrice x + rebate x y k

def Schedule (L : Bag) (tax offset : W → Nat) :=
  ∀ x y k, Link L x y k →
    initialPrice y + 25*k + offset y ≤ toll x y k + tax x + offset x

theorem schedule_bound (r : Ready I L) (nd : I.Nodup) (c : Covers I opt)
    (pos : 7 ≤ opt.length) (run : Run L [g]) (p : Budget (L.filter looped) d)
    (h : Schedule L tax offset) (u : ∀ w, offset w ≤ K) (lK : K ≤ 103) :
    12*(g.length : Int) + 103 ≤ 25*(opt.length : Int) + d + pay tax L + K := by
  obtain ⟨T,e,s,y,_,a⟩ := traceTokens run
  have l : ∀ b ∈ T, 7 < b.word.length := fun _ m => r.1.1 _ (e ▸ mem_map_of_mem m)
  let S := fun b : Account => (initialPrice b.word - inP T b) + offset b.word
  let R := fun b : Account => (finalPrice b.word + outP T b) + tax b.word + offset b.word
  have b : ∀ z ∈ T, S z ≤ 72+K := fun z m => Nat.add_le_add (by have := l z m;unfold initialPrice;omega) (u _)
  have q : Exchange.Compatible T S R := by
    intro i m ni j n nj v su pr len
    have f : i.word ∈ L := e ▸ mem_map_of_mem m
    have t : j.word ∈ L := e ▸ mem_map_of_mem n
    have z := (open_exit r f).2 _ t v su pr len
    simp [IsOpen,ni] at z
    have w := h i.word j.word v.length ⟨f,ni,t,nj,v,su,pr,rfl,by omega⟩
    have := initial_cap T j
    unfold toll at w
    have t := rebate_bound s (by rw [e];exact distinct r) m n su pr
    simp only [S,R]
    omega
  obtain ⟨P,_,_,_,j,v⟩ := p (core T) (by rw [←e,filter_map];rfl) (s.filter _)
  classical
  let f : Sign := fun w => decide (P w)
  specialize v f (fun w i => decide_eq_true i) (fun w i => decide_eq_false (fun m => j w m i))
  have capL : 72+K ≤ 175 := by omega
  have t := settle (T:=T) T tax f (rise capL b) l (by
    intro i m ne
    have := cell capL b q m ne (l _ m)
    simp only [S,R] at this ⊢
    omega)
  rw [e,net f l a] at t
  have := lower25 (rise capL b) r.1 nd c pos
  unfold letters at t
  omega

end Overlap.Stars.Passage
