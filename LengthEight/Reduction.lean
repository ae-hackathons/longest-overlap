import LengthEight.Markers
open List
namespace Overlap
variable {L R M I : Bag} {opt g : W}

def Decomp (I L : Bag) := (∀ w ∈ L, 7 < w.length) ∧ I.Perm (L.flatMap (windows 7))
def Ready (I L : Bag) := Decomp I L ∧ MaxAt 6 L

theorem initial (h : ∀ w ∈ I, w.length = 8) : Decomp I I := by
  constructor
  · intro w m
    rw [h w m];decide
  induction I with
  | nil => exact Perm.refl _
  | cons w T ih =>
    have e : windows 7 w = [w] := by
      have l := h w (mem_cons_self ..)
      rw [windows,l]
      change [((w.drop 0).take 8)] = [w]
      simp [←l]
    rw [flatMap_cons,e,singleton_append]
    exact (ih (fun _ m => h _ (mem_cons_of_mem _ m))).cons _

theorem decomp_step (nd : I.Nodup) (run : Run L R) (d : Decomp I L) :
    Decomp I R ∨ ∃ M, Ready I M ∧ Run M R := by
  induction run with
  | reorder p =>
    obtain ⟨l,e⟩ := d
    exact .inl ⟨fun w m => l w (p.mem_iff.mpr m),e.trans (p.flatMap_right _)⟩
  | trans _ s ih jh =>
    rcases ih d with h|⟨M,h,g⟩
    · exact jh h
    exact .inr ⟨M,h,.trans g s⟩
  | join x v y T m =>
    by_cases e : v.length < 7
    · have a : MaxAt 6 ((x++v)::(v++y)::T) := by
        apply Pairwise.imp _ m
        intro i j b
        exact ⟨fun _ l r => Nat.le_trans (b.1 _ l r) (by omega),fun _ l r => Nat.le_trans (b.2 _ l r) (by omega)⟩
      exact .inr ⟨_,⟨d,a⟩,.join x v y T m⟩
    have u : Clean 7 ((x++v)::(v++y)::T) := d.2.nodup_iff.mp nd
    have w := (pairwise_cons.mp u.maximal).1 (v++y) (mem_cons_self ..)
    have l := w.1 v (suffix_append ..) (prefix_append ..)
    have k : v.length = 7 := by omega
    obtain ⟨dl,p⟩ := d
    left
    constructor
    · intro z mz
      rcases mem_cons.mp mz with rfl|mz
      · have a := dl _ (mem_cons_self ..)
        rw [length_append];omega
      exact dl _ (mem_cons_of_mem _ (mem_cons_of_mem _ mz))
    · rw [flatMap_cons,cut x y k,append_assoc]
      exact p

theorem split_any (nd : I.Nodup) (h : ∀ w ∈ I, w.length = 8) (run : Run I [g]) :
    ∃ L, Ready I L ∧ Run L [g] := by
  rcases decomp_step nd run (initial h) with d|a
  · exact ⟨[g],⟨d,pairwise_singleton ..⟩,.reorder (Perm.refl _)⟩
  exact a

theorem reassemble (nd : I.Nodup) (d : Decomp I L) (h : Run L [g]) : Run I [g] := by
  have clean : Clean 7 (L++[]) := by rw [append_nil];exact d.2.nodup_iff.mp nd
  have f := phase_all d.1 clean
  rw [append_nil,append_nil] at f
  exact .trans (.reorder d.2) (.trans f h)

theorem covers_perm (p : I.Perm L) (c : Covers I opt) : Covers L opt :=
  fun _ m => c _ (p.mem_iff.mpr m)

theorem shortfall (d : Decomp I L) (nd : I.Nodup) (cover : Covers I opt) :
    (L.map length).sum ≤ (opt.length - 7) + 7*L.length := by
  have h : L.flatMap (windows 7) ⊆ windows 7 opt := by
    intro z m
    obtain ⟨y,_,f⟩ := mem_flatMap.mp m
    exact win_iff.mpr ⟨(win_iff.mp f).1,cover _ (d.2.mem_iff.mpr m)⟩
  have q := sublen (d.2.nodup_iff.mp nd) h
  rw [size] at q
  rw [←window_sum (fun w m => Nat.le_of_lt (d.1 w m))]
  omega

def Beats (I : Bag) (opt g : W) := I.Nodup ∧ (∀ w ∈ I, w.length = 8) ∧
  Covers I opt ∧ Run I [g] ∧ 25*opt.length < 12*g.length

theorem obstacles (h : Beats I opt g) (ready : Ready I L) (r : Run L [g]) :
    ¬Six L ∧ (∀ M, L.Perm M → ¬Grouped M) ∧
    13*I.length + 175 < 84*L.length := by
  obtain ⟨nd,_,c,_,u⟩ := h
  have t := shortfall ready.1 nd c
  have l := ready.1.2.length_eq
  have p := window_sum (L:=L) (fun w m => Nat.le_of_lt (ready.1.1 w m))
  obtain ⟨T,e,_,m⟩ := ledger r
  have j := letters_eq e
  unfold letters at j
  have pos : 0 < I.length := by
    apply Classical.byContradiction
    intro b
    have y : L = [] := by
      cases L with
      | nil => rfl
      | cons w L =>
        have v := ready.1.1 _ (mem_cons_self ..)
        rw [flatMap_cons,length_append,size] at l
        omega
    rw [y] at e
    simp at e
    simp [total,e] at m
    omega
  refine ⟨?_,?_,by omega⟩
  · intro a
    have := six_bound a r
    omega
  · intro M pm a
    have q := paired_ceiling a (.trans (.reorder pm.symm) r)
    have := (pm.flatMap_right (windows 7)).length_eq
    omega

theorem exact_reduction :
    (∃ I opt g, Beats I opt g) ↔
    ∃ L opt g, Clean 7 L ∧ (∀ w ∈ L, 7 < w.length) ∧ MaxAt 6 L ∧
      (¬Six L ∧ (∀ M, L.Perm M → ¬Grouped M) ∧
        13*(L.flatMap (windows 7)).length + 175 < 84*L.length) ∧
      Covers (L.flatMap (windows 7)) opt ∧ Run L [g] ∧ 25*opt.length < 12*g.length := by
  constructor
  · rintro ⟨I,opt,g,h⟩
    obtain ⟨L,d,r⟩ := split_any h.1 h.2.1 h.2.2.2.1
    have q := obstacles h d r
    rw [d.1.2.length_eq] at q
    exact ⟨L,opt,g,d.1.2.nodup_iff.mp h.1,d.1.1,d.2,q,
      covers_perm d.1.2 h.2.2.1,r,h.2.2.2.2⟩
  · rintro ⟨L,opt,g,cl,long,_,_,c,r,h⟩
    refine ⟨_,opt,g,cl,?_,c,reassemble cl ⟨long,Perm.refl _⟩ r,h⟩
    intro w m
    obtain ⟨x,_,f⟩ := mem_flatMap.mp m
    exact (win_iff.mp f).1
end Overlap
