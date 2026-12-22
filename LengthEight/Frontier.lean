import LengthEight.SixIslands
open List
namespace Overlap.Stars.Exchange
variable {I L M : Bag} {opt g x y h : W} {d : Int}

def Hazard (L : Bag) :=
  ∃ x ∈ L, first x ≠ lastV x ∧ ∃ y ∈ L, first y ≠ lastV y ∧
  ∃ v : W, v <:+ x ∧ v <+: y ∧
    ((x = y ∧ ((v.length = 6 ∧ x.length ≤ 11) ∨ (v.length = 5 ∧ x.length ≤ 9))) ∨
     (x ≠ y ∧ ((v.length = 6 ∧ x.length+y.length ≤ 19) ∨
                (v.length = 5 ∧ x.length+y.length = 16))))

theorem no_hazard (r : Ready I L) (no : ¬ Hazard L) : OpenTest L := by
  intro x mx nx y my ny v s p l
  have hx := r.1.1 x mx
  have hy := r.1.1 y my
  have z := (open_exit r mx).2 y my v s p l
  simp [IsOpen,nx] at z
  have t := fun k => no ⟨x,mx,nx,y,my,ny,v,s,p,k⟩
  unfold initialPrice finalPrice high
  by_cases eq : x=y
  · subst y
    simp only [ite_true]
    have f : ¬((v.length = 6 ∧ x.length ≤ 11) ∨ (v.length = 5 ∧ x.length ≤ 9)) :=
      fun e => t (.inl ⟨rfl,e⟩)
    omega
  have f : ¬((v.length = 6 ∧ x.length+y.length ≤ 19) ∨
                (v.length = 5 ∧ x.length+y.length = 16)) := fun e => t (.inr ⟨eq,e⟩)
  rw [ite_eq_right eq]
  repeat' first | omega | split

theorem too_short (e : Meets h x) (f : Meets h y) (u : x.length = 11) (v : y.length = 12)
    (l : 8 ≤ h.length) (k : h.length ≤ 12) (nd : Clean 7 [h,x,y]) : False := by
  unfold Clean at nd
  rw [flatMap_cons,nodup_append] at nd
  have no : ∀ z ∈ [x,y], ¬CommonEdge h z := by
    rintro z m ⟨q,i,j⟩
    exact nd.2.2 _ i _ (mem_flatMap.mpr ⟨z,m,j⟩) rfl
  obtain ⟨ch,cx,w,s,i,j⟩ := e
  by_cases a : h.length = 12
  · obtain ⟨_,cy,t,b,p,q⟩ := f
    exact no y (by simp) (shared_edge (p:=5) ch cy a v (by decide)
      ((take_prefix 5 _).isInfix.trans p) ((take_prefix 5 _).isInfix.trans q) (by simp [b]))
  by_cases b : h.length = 11
  · exact no x (by simp) (shared_edge (p:=4) ch cx b u (by decide)
      ((take_prefix 4 _).isInfix.trans i) ((take_prefix 4 _).isInfix.trans j) (by simp [s]))
  have share : Share h x 7 := by
    obtain ⟨r,t,rfl⟩ := i
    obtain ⟨z,k,rfl⟩ := j
    refine ⟨r.length,z.length,by simp [s],by simp [s],?_⟩
    intro i p
    simp only [append_assoc,getElem?_append_right (by omega : r.length ≤ r.length+i),
      getElem?_append_right (by omega : z.length ≤ z.length+i),Nat.add_sub_cancel_left,
      getElem?_append_left (by omega : i < w.length)]
  have := (collision (p:=h.length-7) (q:=4) ch cx (by omega) u (by omega)
    (by decide) share (no x (by simp))).1
  omega

/-- A partition witnessed by geometry alone. The integer is an upper
    bound on the surplus, so negative values can offset other pieces. -/
inductive Sections : Bag → Int → Prop where
  | nil : Sections [] 0
  | solo (w : W) : Sections [w] (175-13*(w.length : Int))
  | five {x y : W} (o : Forces 5 x y) :
      Sections [x,y] (318-13*((x.length : Int)+y.length))
  | pair {h y : W} (p : Cuts.Pair4 h y) : Sections [h,y] 0
  | two {x y : W} (p : Meets x y) (l : 26 ≤ x.length+y.length) : Sections [x,y] 0
  | three {h x y : W} (p : Meets h x) (q : Meets h y) (l : 7 < h.length)
      (u : 7 < x.length) (v : 7 < y.length) (s : 40 ≤ h.length+x.length+y.length) : Sections [h,x,y] (-5)
  | shared {L : Bag} (s : Fives L) : Sections L 19
  | long {h x y : W} (p : Meets h x) (q : Meets h y) (l : 16 ≤ h.length)
      (u : x.length = 11) (v : y.length = 12) : Sections [h,x,y] (-5)
  | append {L M : Bag} {d e : Int} (p : Sections L d) (q : Sections M e) :
      Sections (L++M) (d+e)
  | perm {L M : Bag} {d : Int} (p : L.Perm M) (q : Sections L d) : Sections M d

theorem Sections.budget (p : Sections L d) (nd : Clean 7 L) : Budget L d := by
  induction p with
  | nil =>
    apply raw
    intro T e
    simp at e
    simp [e,letters,total,need]
  | solo x => exact Exchange.solo x
  | five o => exact linked_five o
  | pair p => exact pair_budget p
  | two p l => exact any_two p l
  | three p q l u v s => exact any_three p q l u v s
  | shared p => exact shared_fives p nd
  | long p q l u v => exact longer p q u v l nd
  | append _ _ i j =>
    unfold Clean at nd
    rw [flatMap_append,nodup_append] at nd
    exact (i nd.1).append (j nd.2.1)
  | perm p _ ih => exact (ih ((p.flatMap_right (windows 7)).nodup_iff.mpr nd)).perm p

theorem closed_clean (r : Decomp I L) (nd : I.Nodup) : Clean 7 (L.filter looped) := by
  have e := filter_append_perm looped L
  have k := (e.flatMap_right (windows 7)).nodup_iff.mpr (r.2.nodup_iff.mp nd)
  rw [flatMap_append,nodup_append] at k
  exact k.1

theorem short_opens (r : Ready I L) (nd : I.Nodup) (c : Covers I opt)
    (pos : 7 ≤ opt.length) (run : Run L [g]) (no : ¬ Hazard L)
    (p : Sections (L.filter looped) d) :
    12*(g.length : Int) + 103 ≤ 25*(opt.length : Int) + d :=
  open_bound r.1 nd c pos run (no_hazard r no) (p.budget (closed_clean r.1 nd))

def Cleared (L : Bag) := (∃ d, Sections L d ∧ d ≤ 175) ∨ (∃ n, Islands L n) ∨
    (¬ Hazard L ∧ ∃ d, Sections (L.filter looped) d ∧ d ≤ 103)

theorem cleared_bound (r : Ready I L) (nd : I.Nodup) (c : Covers I opt)
    (pos : 7 ≤ opt.length) (run : Run L [g]) (p : Cleared L) :
    12*g.length ≤ 25*opt.length := by
  rcases p with ⟨d,s,o⟩|⟨n,s⟩|⟨b,d,s,o⟩
  · have := (s.budget (r.1.2.nodup_iff.mp nd)).cover r.1 nd c pos run
    omega
  · have := islands_bound s r.1 nd c run
    omega
  have := short_opens r nd c pos run b s
  omega

def Extended (I : Bag) := MixedInputs I ∨ (∀ L, Ready I L → Cleared L)

theorem extended_exact : Exact8 Extended 25 12 := by
  apply Eight.sharp_class
  · intro r _
    left
    intro L d
    have p := palette_structured (Eight.family_clean r) (Eight.input_mem r)
    exact .inl ⟨p.1,p.2 L d⟩
  intro I opt g nd u s c run
  rcases s with q|q
  · exact mixed_exact.1 I opt g nd u q c run
  obtain ⟨L,r,t⟩ := split_any nd u run
  exact cleared_bound r nd c (long_opt run u c) t (q L r)

theorem remaining (b : Beats I opt g) (r : Ready I L) (t : Run L [g]) :
    ¬Cleared L ∧ (Hazard L ∨ ∀ d, Sections (L.filter looped) d → 103 < d) := by
  obtain ⟨nd,u,c,run,h⟩ := b
  have k : ¬Cleared L := fun p => Nat.not_le.mpr h (cleared_bound r nd c (long_opt run u c) t p)
  refine ⟨k,?_⟩
  by_cases e : Hazard L
  · exact .inl e
  exact .inr (fun d p => Int.lt_of_not_ge (fun z => k (.inr (.inr ⟨e,d,p,z⟩))))
end Overlap.Stars.Exchange
