import LengthEight.InputTest
open List
namespace Overlap.Stars.Exchange
variable {I L A B : Bag} {n : Nat} {g opt : W}

abbrev edges (L : Bag) := L.flatMap (windows 7)

/-- Successive groups may use the same alphabet. A seven-letter join
    between input edges in different groups is forbidden. -/
inductive Districts : Bag → Nat → Prop where
  | nil : Districts [] 0
  | add {A B : Bag} {n : Nat} (shape : Fives A) (rest : Districts B n)
      (apart : ∀ x ∈ edges A, ∀ y ∈ edges B, Both 6 x y) : Districts (A++B) (n+1)
  | perm {A B : Bag} {n : Nat} (p : A.Perm B) (h : Districts A n) : Districts B n

theorem has_edge (p : Fives A) : ∃ x, x ∈ edges A := by
  obtain ⟨P,H,B,t,_,q⟩ := p
  have : ∃ h ∈ P, h.length = 15 := by
    cases t with
    | one r => exact ⟨_,mem_cons_self ..,r.1⟩
    | add r _ _ _ => exact ⟨_,mem_cons_self ..,r.1⟩
  obtain ⟨h,m,l⟩ := this
  obtain ⟨x,i⟩ := length_pos_iff_exists_mem.mp (show 0 < (windows 7 h).length by simp [l])
  exact ⟨x,mem_flatMap.mpr ⟨_,q.mem_iff.mp (mem_append_left B m),i⟩⟩

theorem district_data (p : Districts L n) (nd : Clean 7 L) :
    Budget L (19*(n : Int)) ∧ ∃ tag : W → Nat, range n ⊆ (edges L).map tag ∧
      ∀ x ∈ edges L, ∀ y ∈ edges L, tag x ≠ tag y → Bound 6 x y := by
  induction p with
  | nil =>
    exact ⟨by simpa using Sections.nil.budget nd,fun _ => 0,by simp,by simp [edges]⟩
  | perm p _ ih =>
    have q := p.flatMap_right (windows 7)
    obtain ⟨s,f,u,h⟩ := ih (q.nodup_iff.mpr nd)
    exact ⟨s.perm p,f,fun _ m => (q.map f).mem_iff.mp (u m),
      fun _ i _ j => h _ (q.mem_iff.mpr i) _ (q.mem_iff.mpr j)⟩
  | @add A B n shape _ apart ih =>
    unfold Clean at nd
    rw [flatMap_append,nodup_append] at nd
    obtain ⟨s,f,u,h⟩ := ih nd.2.1
    let t := fun x => if x ∈ edges A then n else f x
    have left : ∀ x ∈ edges A, t x = n := fun _ m => ite_eq_left m
    have right : ∀ x ∈ edges B, t x = f x :=
      fun x m => ite_eq_right (fun j => nd.2.2 x j x m rfl)
    have e : edges (A++B) = edges A ++ edges B := flatMap_append
    refine ⟨((shared_fives shape nd.1).append s).weaken (by omega),t,?_,?_⟩
    · rw [e,range_succ]
      intro j m
      rcases mem_append.mp m with a|b
      · obtain ⟨x,i,rfl⟩ := mem_map.mp (u a)
        exact mem_map.mpr ⟨_,mem_append_right _ i,right _ i⟩
      obtain rfl := mem_singleton.mp b
      obtain ⟨x,i⟩ := has_edge shape
      exact mem_map.mpr ⟨_,mem_append_left _ i,left _ i⟩
    rw [e]
    intro x i y j ne
    rcases mem_append.mp i with a|a <;> rcases mem_append.mp j with b|b
    · exact False.elim (ne ((left x a).trans (left y b).symm))
    · exact (apart _ a _ b).1
    · exact (apart _ b _ a).2
    rw [right x a,right y b] at ne
    exact h _ a _ b ne

theorem districts_bound (p : Districts L n) (r : Decomp I L) (nd : I.Nodup)
    (c : Covers I opt) (t : Run L [g]) : 12*g.length + 6*n ≤ 25*opt.length := by
  obtain ⟨s,f,u,h⟩ := district_data p (r.2.nodup_iff.mp nd)
  let F := fun i : Nat => if i=1 then f else fun _ : W => 0
  let C := fun i : Nat => if i=1 then range n else []
  have present : Present I F C := by
    intro i _ _
    by_cases e : i=1
    · simp only [F,C,ite_eq_left e]
      exact ⟨nodup_range,fun _ m => (r.2.map f).mem_iff.mpr (u m)⟩
    simp [C,e]
  have respects : Respects I F := by
    intro i _ _ x a y b ne
    by_cases e : i=1
    · subst i
      exact h _ (r.2.mem_iff.mp a) _ (r.2.mem_iff.mp b) ne
    simp [F,e] at ne
  have uniform : ∀ w ∈ I, w.length = 8 := by
    intro w m
    obtain ⟨_,_,i⟩ := mem_flatMap.mp (r.2.mem_iff.mp m)
    exact (win_iff.mp i).1
  have j := multilevel nd uniform respects present c
  have v : levels C 7 = n := by simp [levels,C]
  have := s.result r t
  omega
def Certified (L : Bag) :=
  Cleared L ∨ (∃ n, Districts L n) ∨
    ∃ d, Sections (L.filter looped) d ∧ ((¬ Cascade L ∧ d ≤ 81) ∨
    ∃ tax K, K ≤ 103 ∧ d + (pay tax L : Int) + (K : Nat) ≤ 103 ∧
      ∀ x n, Walk L tax x n → n ≤ K)

theorem certified_bound (p : Certified L) (r : Ready I L) (nd : I.Nodup)
    (c : Covers I opt) (pos : 7 ≤ opt.length) (t : Run L [g]) :
    12*g.length ≤ 25*opt.length := by
  rcases p with h|⟨n,h⟩|⟨d,s,a⟩
  · exact cleared_bound r nd c pos t h
  · have := districts_bound h r.1 nd c t
    omega
  have b := s.budget (closed_clean r.1 nd)
  rcases a with ⟨q,l⟩|⟨tax,K,l,e,w⟩
  · have := isolated r nd c pos t b q
    omega
  obtain ⟨f,h,u⟩ := bounded_walks.mp w
  have := route_bound r nd c pos t b h u l
  omega

def Covered (I : Bag) := Routed I ∨ ∀ L, Ready I L → Certified L

theorem covered_exact : Exact8 Covered 25 12 := by
  apply Eight.sharp_class
  · intro r _
    left;left;left;left
    intro L d
    have p := palette_structured (Eight.family_clean r) (Eight.input_mem r)
    exact .inl ⟨p.1,p.2 L d⟩
  intro I opt g nd u s c run
  rcases s with q|q
  · exact routed_exact.1 I opt g nd u q c run
  obtain ⟨L,r,t⟩ := split_any nd u run
  exact certified_bound (q L r) r nd c (long_opt run u c) t

theorem residual_obstruction (b : Beats I opt g) :
    (Twin I ∨ LocalPattern I) ∧ ¬Covered I ∧
    ∃ L, Ready I L ∧ Run L [g] ∧ ¬Certified L := by
  have ⟨nd,u,c,s,h⟩ := b
  obtain ⟨L,r,t⟩ := split_any nd u s
  exact ⟨input_obstruction b,fun p => Nat.not_le.mpr h (covered_exact.1 I opt g nd u p c s),
    L,r,t,fun p => Nat.not_le.mpr h (certified_bound p r nd c (long_opt s u c) t)⟩
end Overlap.Stars.Exchange
