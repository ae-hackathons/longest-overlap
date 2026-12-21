import LengthEight.Levels
open List
namespace Overlap.Stars
variable {I L : Bag} {F : Labels} {C : Classes} {g opt : W} {n : Nat}

theorem separated_bound (nd : I.Nodup) (d : Decomp I L) (run : Run L [g])
    (c : Covers I opt) (r : Respects I F) (e : Present I F C) (p : Forest L n) :
    12*g.length + 25*levels C 7 ≤ 25*opt.length + n := by
  have u : ∀ x ∈ I, x.length = 8 := by
    intro x m
    obtain ⟨_,_,j⟩ := mem_flatMap.mp (d.2.mem_iff.mp m)
    exact (win_iff.mp j).1
  obtain ⟨T,f,s,b⟩ := ledger run
  have v := multilevel nd u r e c
  have k := forest_cost p (d.2.nodup_iff.mp nd) f s
  have m := window_sum (L:=L) (fun w j => Nat.le_of_lt (d.1 w j))
  rw [←d.2.length_eq] at m
  have h := letters_eq f
  have l : T.length=L.length := by rw [←f,length_map]
  unfold Paid at k
  unfold letters at k h
  omega

def Separated (I : Bag) := ∀ L, Ready I L →
  (¬ TinyOpen I ∧ Classified (L.filter looped)) ∨
  ∃ n, Forest L n ∧ (n ≤ 175 ∨ ∃ F C, Respects I F ∧ Present I F C ∧ n ≤ 25*levels C 7)

theorem protected_subset (h : Protected I) : Separated I := by
  intro L r
  rcases h L r with q|⟨n,v,b⟩
  · exact .inl q
  exact .inr ⟨n,b,.inl v⟩

theorem separated_exact : Exact8 Separated 25 12 := by
  apply Eight.sharp_class
  · intro r _ L d
    have p := palette_structured (Eight.family_clean r) (Eight.input_mem r)
    exact .inl ⟨p.1,p.2 L d⟩
  intro I opt g nd u s c run
  obtain ⟨L,r,t⟩ := split_any nd u run
  have z := long_opt run u c
  rcases s L r with ⟨no,b⟩|⟨n,f,m⟩
  · have := combined r t nd c z (automatic r nd no) b.funded
    omega
  rcases m with m|⟨F,C,x,y,h⟩
  · have := forest_bound f r nd c z t
    omega
  have := separated_bound nd r.1 t c x y f
  omega

theorem required_budget (h : Beats I opt g) (a : Ready I L) (run : Run L [g])
    (r : Respects I F) (e : Present I F C) (p : Forest L n) :
    25*levels C 7 < n ∧ 175 < n := by
  have := separated_bound h.1 a.1 run h.2.2.1 r e p
  exact ⟨by have := h.2.2.2.2;omega,necessary h a run p⟩

/-- Arbitrarily many groups of bounded charge. Only cross-group overlaps
    between original inputs are restricted. -/
theorem separated_groups {tags : List Nat} {tag : W → Nat}
    (nd : I.Nodup) (d : Decomp I L) (run : Run L [g]) (c : Covers I opt)
    (u : ∀ x ∈ I, ∀ y ∈ I, tag x ≠ tag y → Bound 3 x y)
    (a : tags.Nodup) (b : tags ⊆ I.map tag)
    (p : Forest L n) (k : n ≤ 100*tags.length) :
    12*g.length ≤ 25*opt.length := by
  let F := fun t : Nat => if t ≤ 4 then tag else fun _ : W => 0
  let C := fun t : Nat => if t ≤ 4 then tags else []
  have e : Present I F C := by
    intro t _ _
    by_cases h : t ≤ 4
    · simpa [C,F,h] using And.intro a b
    simp [C,h]
  have r : Respects I F := by
    intro t lo hi x m y v h
    by_cases q : t ≤ 4
    · simp [F,q] at h
      exact fun w s z => Nat.le_trans (u x m y v h w s z) (by omega)
    simp [F,q] at h
  have l : levels C 7 = 4*tags.length := by simp [levels,C];omega
  have := separated_bound nd d run c r e p
  omega
end Overlap.Stars
