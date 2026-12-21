import LengthEight.Comparison
open List
namespace Overlap
variable {L I : Bag} {opt g : W}

def Classified (L : Bag) :=
  Six L ∨ (∃ M, L.Perm M ∧ Grouped M) ∨
    ∃ J, J.Nodup ∧ Ready J L ∧ Eight.Palette J

/-- No quantification over greedy runs, costs, or covers.
    All trails tested here are made of distinct input edges. -/
def Structured (I : Bag) :=
  ¬ TinyOpen I ∧ ∀ L, Ready I L → Classified (L.filter looped)

theorem Classified.funded (h : Classified L) : Funded L := by
  rcases h with s|⟨M,p,q⟩|⟨J,n,r,b⟩
  · exact via_six s
  · exact via_pairs p q
  · exact via_palette r n b

theorem palette_structured (nd : I.Nodup) (b : Eight.Palette I) : Structured I := by
  constructor
  · rintro ⟨w,_,e,_⟩
    have := b.1 (first w)
    unfold Excess at e;omega
  intro L r
  have e : ∀ w ∈ L, first w = lastV w := by
    intro w m
    obtain ⟨z,l,p,s⟩ := closed_all r b.1 _ m
    rw [prefix_iff_eq_take] at p
    rw [suffix_iff_eq_drop] at s
    rw [l] at p s
    exact p.symm.trans s
  have k : L.filter looped = L := filter_eq_self.mpr (fun _ m => decide_eq_true (e _ m))
  rw [k]
  exact .inr (.inr ⟨I,nd,r,b⟩)

theorem structured_bound (nd : I.Nodup) (u : ∀ x ∈ I, x.length = 8)
    (s : Structured I) (c : Covers I opt) (run : Run I [g]) :
    12*g.length + 126 ≤ 25*opt.length := by
  obtain ⟨L,r,t⟩ := split_any nd u run
  exact combined r t nd c (long_opt run u c) (automatic r nd s.1) (s.2 L r).funded

theorem structured_exact : Exact8 Structured 25 12 := by
  apply Eight.sharp_class
  · exact fun r _ => palette_structured (Eight.family_clean r) (Eight.input_mem r)
  intro I opt g nd u s c run
  have := structured_bound nd u s c run
  omega

theorem sharper_reduction :
    ¬ Exact8 (fun _ => True) 25 12 ↔
    ∃ I L opt g, Beats I opt g ∧ Ready I L ∧ Run L [g] ∧
      (TinyOpen I ∨ (TinyLoop I ∧ ¬ Classified (L.filter looped))) ∧
      (∀ j, (∀ w ∈ L, Border w (j w)) →
        13*I.length + 21*pay IsOpen L + 126 < 56*L.length + 4*pay j L) ∧
      ¬Six L ∧ (∀ M, L.Perm M → ¬Grouped M) ∧ 13*I.length+175 < 84*L.length := by
  rw [Eight.unrestricted_iff,Classical.not_not]
  constructor
  · rintro ⟨I,opt,g,h⟩
    obtain ⟨nd,u,c,run,e⟩ := h
    obtain ⟨L,r,t⟩ := split_any nd u run
    have z := long_opt run u c
    have b : Beats I opt g := ⟨nd,u,c,run,e⟩
    refine ⟨I,L,opt,g,b,r,t,?_,?_,obstacles b r t⟩
    · by_cases o : TinyOpen I
      · exact .inl o
      refine .inr ⟨(necessary_local b).resolve_left o,?_⟩
      intro k
      have := combined r t nd c z (automatic r nd o) k.funded
      omega
    intro j v
    have := universal r t nd c z v
    omega
  · rintro ⟨I,_,opt,g,b,_⟩
    exact ⟨I,opt,g,b⟩
end Overlap
