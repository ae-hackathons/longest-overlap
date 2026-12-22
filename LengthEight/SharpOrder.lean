import LengthEight.PairOrder
open List
namespace Overlap.Ordered
open Stars Stars.Passage
variable {J I L M : Bag} {g opt : W} {r : Nat}

theorem heavy_pool (i : Nat) : 40 ≤ pay penalty (Eight.pool i) := by
  have h (a b c d : Nat) : 10 ≤ penalty [a,b,c,d,a,b,c,d] := weight_le (p:=4) (by rfl)
  have := h 0 0 (tag i) 1
  have := h 0 (tag i) 1 0
  have := h (tag i) 1 0 0
  have := h 1 0 0 (tag i)
  simp only [Eight.pool,pay,map_cons,map_nil,sum_cons,sum_nil]
  omega

theorem heavy_input (r : Nat) : 40*r ≤ pay penalty (Eight.input r) := by
  have q (A : List Nat) : 40*A.length ≤ pay penalty (A.flatMap Eight.pool) := by
    induction A with
    | nil => exact Nat.le_refl _
    | cons i A ih =>
      have := heavy_pool i
      simp only [length_cons,flatMap_cons,pay,map_append,sum_append] at this ih ⊢
      omega
  rw [Eight.input,pay_perm (Eight.by_blocks (range r))]
  simpa using q (range r)

theorem sharp_path (hr : 0 < r) (p : Best (Eight.input r) J) :
    gain J = 7*(12*r-1) ∧ sumPath gap J = 0 := by
  obtain ⟨nd,l,u,⟨w,c,e,_⟩,_⟩ := Eight.family_exact r hr
  have := best_length nd u c p
  have v := affine (a:=15) (b:=1) (c:=105) p.1 nd (by
    intro x m y n _
    have := (overlap (u _ m) (u _ n)).1
    unfold gap;omega)
  rw [←p.1.length_eq] at v
  omega

theorem order_limit (hr : 3 ≤ r) :
    (∀ J, Best (Eight.input r) J → 104 + sumPath gap J < pay penalty (Eight.input r)) ∧
    (∀ opt g, Covers (Eight.input r) opt → Run (Eight.input r) [g] → 12*g.length ≤ 25*opt.length) := by
  constructor
  · intro J p
    have := (sharp_path (by omega) p).2
    have := heavy_input r
    omega
  intro opt g c t
  obtain ⟨_,_,_,⟨w,_,e,d,_⟩,⟨z,_,f,b⟩⟩ := Eight.family_exact r (by omega)
  have := d _ c
  have := b _ t
  omega

def PathTest (I : Bag) := ∀ L M, Ready I L → Stopped L M →
  ∃ J, Best I J ∧ pay risk7 L + pay risk6 M ≤ 104 + sumPath gap J

theorem sufficient (nd : I.Nodup) (u : Uniform I) (run : Run I [g]) (c : Covers I opt)
    (p : PathTest I) : 12*g.length ≤ 25*opt.length := by
  obtain ⟨L,r,t⟩ := split_any nd u run
  obtain ⟨M,s,m,b⟩ := divide t r.2
  obtain ⟨J,q,a⟩ := p L M r ⟨s,m⟩
  obtain ⟨F,h,v⟩ := ordered_bound r ⟨s,m⟩ b u q.1 (nonempty run u)
  have := gap_le (raised_lift h L) J
  have := best_length nd u c q
  omega

theorem test_of_order (h : ∃ J, Best I J ∧ pay penalty I ≤ 104 + sumPath gap J) : PathTest I := by
  obtain ⟨J,q,a⟩ := h
  intro L M r s
  have := save_stage s.1 r.1.1
  have z := raw_charge r.1.1
  rw [←pay_perm r.1.2] at z
  exact ⟨J,q,by omega⟩

def Extended (I : Bag) := CombinedInputs I ∨ PathTest I

theorem ordered_exact : Exact8 Extended 25 12 := by
  constructor
  · intro I opt g nd u a c run
    rcases a with h|h
    · exact combined_exact.1 I opt g nd u h c run
    exact sufficient nd u run c h
  intro p q a b
  obtain ⟨I,o,g,n,u,h,e,c,r,k,t⟩ := combined_exact.2 p q a b
  exact ⟨I,o,g,n,u,.inl h,e,c,r,k,t⟩

theorem obstruction (b : Beats I opt g) :
    ¬ Extended I ∧ ∃ L M, Ready I L ∧ Stopped L M ∧ Run M [g] ∧ ¬ ClearedNow L ∧
      pay risk7 L + pay risk6 M ≤ pay penalty I ∧
      ∀ J, Best I J → 104 + sumPath gap J < pay risk7 L + pay risk6 M := by
  have ⟨nd,u,c,run,h⟩ := b
  obtain ⟨L,r,t⟩ := split_any nd u run
  obtain ⟨M,s,m,k⟩ := divide t r.2
  have := save_stage s r.1.1
  have z := raw_charge r.1.1
  rw [←pay_perm r.1.2] at z
  refine ⟨fun a => Nat.not_le.mpr h (ordered_exact.1 I opt g nd u a c run),
    L,M,r,⟨s,m⟩,k,excludes b r t,by omega,?_⟩
  intro J p
  obtain ⟨F,v,e⟩ := ordered_bound r ⟨s,m⟩ k u p.1 (nonempty run u)
  have := gap_le (raised_lift v L) J
  have := best_length nd u c p
  omega
end Overlap.Ordered
