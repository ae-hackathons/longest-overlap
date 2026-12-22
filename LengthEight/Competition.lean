import LengthEight.AssignmentDual
open List
namespace Overlap.Stars.Passage
open Exchange
variable {I L : Bag} {P : Slots} {x y opt g : W} {d : Int} {k : Nat} {F H : W → Nat}
set_option maxHeartbeats 1200000

theorem pay_both (U V : W → Nat) (L : Bag) :
    pay (fun w => U w + V w) L = pay U L + pay V L := by
  induction L with
  | nil => simp [pay]
  | cons a L ih => simp only [pay,map_cons,sum_cons] at ih ⊢;omega

theorem endpoints (r : Ready I L) (nd : I.Nodup) (c : Covers I opt)
    (pos : 7 ≤ opt.length) (run : Run L [g]) (p : Budget (L.filter looped) d)
    (h : ∀ x y k, Link L x y k → shortage x y k ≤ H x + F y) :
    12*(g.length : Int) + 103 ≤ 25*(opt.length : Int) + d + (pay F L + pay H L : Nat) := by
  obtain ⟨T,e,s,y,_,a⟩ := traceTokens run
  have l : ∀ b ∈ T, 7 < b.word.length := fun _ m => r.1.1 _ (e ▸ mem_map_of_mem m)
  let S := fun b : Account => (initialPrice b.word - inP T b) - F b.word
  let R := fun b : Account => (finalPrice b.word + outP T b) + H b.word
  have b : ∀ z ∈ T, S z ≤ 72 := by
    intro z m
    have := l z m
    unfold S initialPrice;omega
  have q : Exchange.Compatible T S R := by
    intro i m ni j n nj v su pr len
    have f : i.word ∈ L := e ▸ mem_map_of_mem m
    have t : j.word ∈ L := e ▸ mem_map_of_mem n
    have z := (open_exit r f).2 _ t v su pr len
    simp [IsOpen,ni] at z
    have w := h i.word j.word v.length ⟨f,ni,t,nj,v,su,pr,rfl,by omega⟩
    have := initial_cap T j
    unfold shortage toll at w
    have t := rebate_bound s (by rw [e];exact distinct r) m n su pr
    simp only [S,R]
    omega
  obtain ⟨P,_,_,_,j,v⟩ := p (core T) (by rw [←e,filter_map];rfl) (s.filter _)
  classical
  let f : Sign := fun w => decide (P w)
  specialize v f (fun w i => decide_eq_true i) (fun w i => decide_eq_false (fun m => j w m i))
  have capL : 72 ≤ 175 := by omega
  have t := settle (T:=T) T (fun w => F w + H w) f (rise capL b) l (by
    intro i m ne
    have := cell capL b q m ne (l _ m)
    simp only [S,R] at this ⊢
    omega)
  rw [e,net f l a,pay_both] at t
  have := lower25 (rise capL b) r.1 nd c pos
  unfold letters at t
  omega


def Claim (L : Bag) (x y : W) (n : Nat) := ∃ k, Link L x y k ∧ shortage x y k = n

noncomputable def demand (L : Bag) (x y : W) :=
  Classical.choose (peak (Claim L x y) 46)

theorem demand_le (L : Bag) (x y : W) : demand L x y ≤ 46 :=
  (Classical.choose_spec (peak (Claim L x y) 46)).1

theorem demand_ge (r : Ready I L) (u : Link L x y k) : shortage x y k ≤ demand L x y := by
  have b : k ≤ 6 := by obtain ⟨_,_,_,_,_,_,_,_,t⟩ := u;exact t
  exact (Classical.choose_spec (peak (Claim L x y) 46)).2.2 _
    (shortage_bound (r.1.1 _ u.1) (r.1.1 _ u.2.2.1) b).1 ⟨_,u,rfl⟩

theorem demand_type (r : Ready I L) (h : 0 < demand L x y) :
    ∃ k, Link L x y k ∧ demand L x y = shortage x y k ∧
      ((x = y ∧ ((k=6 ∧ x.length ≤ 11) ∨ (k=5 ∧ x.length ≤ 9))) ∨
       (x ≠ y ∧ k=6 ∧ x.length+y.length ≤ 19 ∧ demand L x y ≤ 18)) := by
  have t : demand L x y = 0 ∨ Claim L x y (demand L x y) :=
    (Classical.choose_spec (peak (Claim L x y) 46)).2.1
  obtain ⟨k,u,e⟩ := t.resolve_left (by omega)
  have b : k ≤ 6 := by obtain ⟨_,_,_,_,_,_,_,_,t⟩ := u;exact t
  have l := r.1.1 _ u.1
  have n := r.1.1 _ u.2.2.1
  refine ⟨k,u,e.symm,?_⟩
  by_cases eq : x=y
  · subst y
    left
    simp [shortage,toll,rebate,initialPrice,finalPrice] at e
    exact ⟨rfl,by omega⟩
  have f := shortage_bound l n b
  have g := f.2.2 eq (by omega)
  exact .inr ⟨eq,g.1,g.2,by rw [←e];exact f.2.1 eq⟩

theorem matching_bound (r : Ready I L) (nd : I.Nodup) (c : Covers I opt)
    (pos : 7 ≤ opt.length) (run : Run L [g]) (p : Budget (L.filter looped) d)
    (v : Best (demand L) L P) :
    12*(g.length : Int) + 103 ≤ 25*(opt.length : Int) + d + score (demand L) P := by
  obtain ⟨F,H,t,u⟩ := duality (distinct r) v
  rw [←t]
  exact endpoints r nd c pos run p (fun _ _ _ z =>
    Nat.le_trans (demand_ge r z) (u _ z.1 _ z.2.2.1))

theorem matching_needed (b : Beats I opt g) (r : Ready I L) (t : Run L [g])
    (p : Budget (L.filter looped) d) :
    ∃ P, Assignment L P ∧ 103 < d + (score (demand L) P : Int) := by
  obtain ⟨P,v⟩ := best_exists _ L (demand_le L)
  obtain ⟨nd,u,c,s,h⟩ := b
  have := matching_bound r nd c (long_opt s u c) t p v
  exact ⟨P,v.1,by omega⟩
end Overlap.Stars.Passage
