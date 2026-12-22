import LengthEight.CombinePass
open List
namespace Overlap.Stars.Passage
variable {I L B : Bag} {x y opt g : W} {F H : W → Nat} {f : W → Bool}

theorem nonempty (run : Run I [g]) (u : ∀ x ∈ I, x.length = 8) : I ≠ [] := by
  intro e
  subst I
  have := long_opt (opt:=[]) run u (by simp [Covers])
  contradiction

theorem low_overlap (nd : I.Nodup) (u : ∀ x ∈ I, x.length = 8) (c : Covers I opt)
    (run : Run I [g]) (h : MaxAt 5 I) : g.length + 8 ≤ 2*opt.length := by
  have p : Surcharge I (fun _ => 0) (fun _ => 0) := by
    intro x i y j e z a b
    suffices Both 5 x y from this.1 _ a b
    clear c run nd u
    induction I with
    | nil => contradiction
    | cons w I ih =>
      obtain ⟨k,p⟩ := pairwise_cons.mp h
      rcases mem_cons.mp i with rfl|i'
      · rcases mem_cons.mp j with rfl|j'
        · contradiction
        exact k _ j'
      rcases mem_cons.mp j with rfl|j'
      · exact ⟨(k _ i').2,(k _ i').1⟩
      exact ih p i' j'
  have := perturbation nd u c run p
  rw [flat_charge,Nat.mul_zero] at this
  omega

theorem tax_distance (nd : I.Nodup) (u : ∀ x ∈ I, x.length = 8) (c : Covers I opt)
    (ne : I ≠ []) (tax : Surcharge I F H) :
    3*I.length + 5 ≤ opt.length + pay F I + pay H I := by
  have p : Prices I (fun x => 4 + 4*F x) (fun y => 0 + 4*H y) := by
    intro x i y j r z a b
    dsimp only
    have := tax x i y j r z a b
    omega
  obtain ⟨w,t,_,z⟩ := visit p nd u c ne
  rw [pay_add,pay_add,flat_charge,flat_charge] at z
  have := t.length_le
  omega

theorem required_tax (b : Beats I opt g) (tax : Surcharge I F H) :
    opt.length + 96 < 24*(pay F I + pay H I) ∧
    3*I.length + 101 < 25*(pay F I + pay H I) := by
  obtain ⟨nd,u,c,run,h⟩ := b
  have := perturbation nd u c run tax
  have := tax_distance nd u c (nonempty run u) tax
  omega

def Simple (I : Bag) := ∃ F H, Surcharge I F H ∧ 25*(pay F I + pay H I) ≤ 3*I.length + 101

theorem no_regular (b : Beats I opt g) : ∃ w ∈ I, ¬ Regular w := by
  obtain ⟨nd,u,c,run,h⟩ := b
  apply Classical.byContradiction
  intro p
  have := regular_bound nd u (fun w m => Classical.byContradiction (fun n => p ⟨w,m,n⟩)) c run
  omega

def Remains (f : W → Bool) (L : Bag) := L.filter (pale f)

def Partition (L : Bag) (f : W → Bool) :=
  (∀ w ∈ L, Mono f w) ∧ ∀ x ∈ rawEdges (L.filter (shade f)), Regular x

def Limit (B : Bag) := if rawEdges B = [] then 104 else 133

theorem to_allow (l : ∀ w ∈ B, 7 < w.length) {d : Nat}
    (p : ∀ T : List Account, T.map Account.word = B → T.Pairwise Safe → Paid T d) :
    Allow B (rawEdges B).length d := by
  intro T e s
  have q := p T e s
  have t := window_sum (L:=B) (fun w m => Nat.le_of_lt (l _ m))
  have k := letters_eq e
  have v : T.length = B.length := by rw [←e,length_map]
  unfold Paid at q
  unfold rawEdges
  omega

theorem complement (b : Beats I opt g) (r : Ready I L) (t : Run L [g]) (s : Partition L f) :
    ¬ Allow (Remains f L) (rawEdges (Remains f L)).length (Limit (Remains f L)) := by
  obtain ⟨nd,u,c,run,h⟩ := b
  intro k
  exact Nat.not_le.mpr h (residual_mix nd u c (nonempty run u) r t s.1 s.2 k)

theorem remainder_size (b : Beats I opt g) (r : Ready I L) (t : Run L [g]) (s : Partition L f) :
    let B := Remains f L
    133 + 13*(rawEdges B).length < 84*B.length ∧
    (2 ≤ B.length) ∧ (B.length = 2 → (rawEdges B).length = 2) := by
  let B := Remains f L
  have l : ∀ w ∈ B, 7 < w.length := fun _ m => r.1.1 _ (mem_filter.mp m).1
  have lower : B.length ≤ (rawEdges B).length := by
    suffices ∀ J : Bag, (∀ w ∈ J, 7 < w.length) → J.length ≤ (rawEdges J).length from this B l
    intro J
    induction J with
    | nil => simp
    | cons w J ih =>
      intro p
      have := p _ (mem_cons_self ..)
      have := ih (fun _ m => p _ (mem_cons_of_mem _ m))
      simp only [rawEdges,flatMap_cons,length_append,size,length_cons] at *
      omega
  have z : 133 + 13*(rawEdges B).length < 84*B.length := by
    apply Nat.lt_of_not_ge
    intro h
    apply complement b r t s
    apply to_allow l
    intro T e _
    have x := window_sum (L:=B) (fun w m => Nat.le_of_lt (l _ m))
    have k := letters_eq e
    have v : T.length = B.length := by rw [←e,length_map]
    change Paid T (Limit B)
    unfold Paid Limit
    unfold rawEdges at *
    split
    next i => rw [i] at lower;rw [length_nil] at lower;omega
    omega
  change _ ∧ 2 ≤ B.length ∧ (B.length = 2 → (rawEdges B).length = 2)
  exact ⟨z,by omega,by intro;omega⟩

theorem forest_complement (b : Beats I opt g) (r : Ready I L) (t : Run L [g])
    (s : Partition L f) {n : Nat} (forest : Forest (Remains f L) n) : 133 < n := by
  have e := (remainder_size b r t s).2.1
  have l : ∀ w ∈ Remains f L, 7 < w.length := fun _ m => r.1.1 _ (mem_filter.mp m).1
  have nd : Clean 7 (Remains f L) := by
    have h := (filter_append_perm (pale f) L).flatMap_right (windows 7)
    have d := h.nodup_iff.mpr (r.1.2.nodup_iff.mp b.1)
    rw [flatMap_append,nodup_append] at d
    exact d.1
  have ne : rawEdges (Remains f L) ≠ [] := by
    obtain ⟨w,m⟩ := length_pos_iff_exists_mem.mp (show 0 < (Remains f L).length by omega)
    obtain ⟨x,i⟩ := length_pos_iff_exists_mem.mp (show 0 < (windows 7 w).length by rw [size];have := l w m;omega)
    exact ne_nil_of_mem (mem_flatMap.mpr ⟨_,m,i⟩)
  apply Nat.lt_of_not_ge
  intro o
  apply complement b r t s
  unfold Limit
  rw [ite_eq_right ne]
  apply to_allow l
  intro T k p
  have h := forest_cost forest nd k p
  unfold Paid at *
  omega
end Overlap.Stars.Passage
