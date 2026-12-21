import LengthEight.Hybrid
open List
namespace Overlap
variable {L I : Bag} {w x y opt g : W}

def Excess (I : Bag) (z : W) := (I.map lastV).count z < (I.map first).count z
def Deficit (I : Bag) (z : W) := (I.map first).count z < (I.map lastV).count z
theorem transfer (d : Decomp I L) (z : W) :
    (I.map first).count z + (L.map lastV).count z =
      (I.map lastV).count z + (L.map first).count z := by
  rw [(d.2.map first).count_eq,(d.2.map lastV).count_eq]
  have l := d.1
  clear d
  induction L with
  | nil => rfl
  | cons w L ih =>
    have i := ih (fun x m => l x (mem_cons_of_mem _ m))
    have g := flow z (Nat.le_of_lt (l _ (mem_cons_self ..)))
    simp only [flatMap_cons,map_append,count_append,map_cons,count_cons,count_nil] at g ⊢
    omega

theorem coincident (r : MaxAt 6 L) (a : x ∈ L) (b : y ∈ L)
    (l : 7 < x.length) (h : lastV x = first y) : x = y := by
  induction L with
  | nil => contradiction
  | cons w L ih =>
    obtain ⟨p,q⟩ := pairwise_cons.mp r
    rcases mem_cons.mp a with rfl|m
    · rcases mem_cons.mp b with rfl|n
      · rfl
      exact (touch (Nat.le_of_lt l) h (p _ n).1).elim
    rcases mem_cons.mp b with rfl|n
    · exact (touch (Nat.le_of_lt l) h (p _ m).2).elim
    exact ih q m n

theorem terminals (r : Ready I L) (m : w ∈ L) (ne : first w ≠ lastV w) :
    Excess I (first w) ∧ Deficit I (lastV w) := by
  have a : 0 < (L.map first).count (first w) := count_pos_iff.mpr (mem_map_of_mem m)
  have b : 0 < (L.map lastV).count (lastV w) := count_pos_iff.mpr (mem_map_of_mem m)
  have u := transfer r.1 (first w)
  have v := transfer r.1 (lastV w)
  constructor
  · unfold Excess
    suffices (L.map lastV).count (first w) = 0 by omega
    apply Nat.eq_zero_of_not_pos
    intro t
    obtain ⟨x,mx,e⟩ := mem_map.mp (count_pos_iff.mp t)
    have := coincident r.2 mx m (r.1.1 _ mx) e
    subst x
    exact ne e.symm
  · unfold Deficit
    suffices (L.map first).count (lastV w) = 0 by omega
    apply Nat.eq_zero_of_not_pos
    intro t
    obtain ⟨x,mx,e⟩ := mem_map.mp (count_pos_iff.mp t)
    have := coincident r.2 m mx (r.1.1 _ m) e.symm
    subst x
    exact ne e

def Trail (I : Bag) (w : W) :=
  7 < w.length ∧ (windows 7 w).Nodup ∧ windows 7 w ⊆ I
def TinyOpen (I : Bag) := ∃ w, Trail I w ∧ Excess I (first w) ∧ Deficit I (lastV w) ∧
    (w.length ≤ 9 ∨ (w.length = 10 ∧ ¬ Border w 1) ∨ (w.length = 11 ∧ ¬ Border w 4))
def TinyLoop (I : Bag) := ∃ w, Trail I w ∧ w.length ≤ 13 ∧ first w = lastV w

theorem trail_of_mem (r : Ready I L) (nd : I.Nodup) (m : w ∈ L) : Trail I w := by
  refine ⟨r.1.1 _ m,?_,fun _ k => r.1.2.mem_iff.mpr (mem_flatMap.mpr ⟨w,m,k⟩)⟩
  have n := r.1.2.nodup_iff.mp nd
  obtain ⟨a,b,e⟩ := mem_iff_append.mp m
  rw [e,flatMap_append,flatMap_cons] at n
  exact (nodup_append.mp (nodup_append.mp n).2.1).1

def limit (x : W) :=
  if first x = lastV x then 7 else if x.length = 10 then 1 else if x.length = 11 then 4 else 6

theorem automatic (r : Ready I L) (nd : I.Nodup) (no : ¬ TinyOpen I) :
    Light L limit := by
  have aux : ∀ w ∈ L, first w ≠ lastV w →
      10 ≤ w.length ∧ (w.length = 10 → Border w 1) ∧ (w.length = 11 → Border w 4) := by
    intro w m ne
    obtain ⟨a,b⟩ := terminals r m ne
    have n := trail_of_mem r nd m
    exact ⟨Nat.le_of_not_lt (fun l => no ⟨w,n,a,b,.inl (by omega)⟩),
      fun e => Classical.byContradiction (fun z => no ⟨w,n,a,b,.inr (.inl ⟨e,z⟩)⟩),
      fun e => Classical.byContradiction (fun z => no ⟨w,n,a,b,.inr (.inr ⟨e,z⟩)⟩)⟩
  constructor
  · intro w m
    unfold limit
    split
    · exact fun _ _ _ t => t
    next n =>
      obtain ⟨_,h,k⟩ := aux _ m n
      split
      next e => exact h e
      split
      next e => exact k e
      intro z a b l
      by_cases q : z.length = 7
      · rw [prefix_iff_eq_take,q] at b
        rw [suffix_iff_eq_drop,q] at a
        exact (n (b.symm.trans a)).elim
      omega
  · intro w m n
    have := (aux _ m n).1
    simp only [limit,n,ite_false]
    split
    · omega
    split <;> omega

theorem necessary_local (h : Beats I opt g) : TinyOpen I ∨ TinyLoop I := by
  obtain ⟨nd,u,c,run,e⟩ := h
  obtain ⟨L,r,t⟩ := split_any nd u run
  by_cases o : TinyOpen I
  · exact .inl o
  right
  apply Classical.byContradiction
  intro n
  have s : Six (L.filter looped) := by
    intro w m
    obtain ⟨mw,b⟩ := mem_filter.mp m
    have p : 13 < w.length := Nat.lt_of_not_ge (fun k =>
      n ⟨w,trail_of_mem r nd mw,k,of_decide_eq_true b⟩)
    exact ⟨by omega,fun _ => by omega⟩
  have := combined r t nd c (long_opt run u c) (automatic r nd o) (via_six s)
  omega
end Overlap
