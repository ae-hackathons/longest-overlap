import LengthEight.Chains
open List
namespace Overlap.Stars.Exchange
variable {I L M : Bag} {x y z opt g : W} {k j : Nat}

def Twin (I : Bag) :=
  ∃ x y, Trail I x ∧ Trail I y ∧ first x = lastV x ∧ first y = lastV y ∧
    x.length ≤ 13 ∧ y.length ≤ 13 ∧ ¬CommonEdge x y

def Terminal (I : Bag) (w : W) :=
  Trail I w ∧ Excess I (first w) ∧ Deficit I (lastV w)

def MatchAt (x y : W) (k : Nat) :=
  ∃ v : W, v <:+ x ∧ v <+: y ∧ v.length = k ∧ k ≤ 6

def LocalPattern (I : Bag) :=
  (∃ y j, Terminal I y ∧ MatchAt y y j ∧
    ((j=6 ∧ y.length ≤ 11) ∨ (j=5 ∧ y.length ≤ 9))) ∨
  ∃ x y z k j, Terminal I x ∧ Terminal I y ∧ Terminal I z ∧
    MatchAt x y k ∧ MatchAt y z j ∧ y ≠ z ∧ x.length ≤ 14 ∧ 4 ≤ k ∧
    ((j=6 ∧ y.length+z.length ≤ 19) ∨ (j=5 ∧ y.length+z.length = 16)) ∧
    debit x y k < initialPrice y + 25*k + gap y z j

theorem link_data (r : Ready I L) (nd : I.Nodup) (h : Link L x y k) :
    Terminal I x ∧ Terminal I y ∧ MatchAt x y k ∧ k ≤ 6 := by
  obtain ⟨m,i,n,j,w⟩ := h
  exact ⟨⟨trail_of_mem r nd m,terminals r m i⟩,⟨trail_of_mem r nd n,terminals r n j⟩,
    w,by obtain ⟨_,_,_,_,b⟩ := w;exact b⟩

theorem local_of_cascade (r : Ready I L) (nd : I.Nodup) (h : Cascade L) : LocalPattern I := by
  obtain ⟨x,y,z,k,j,u,v,l,a⟩ := h
  obtain ⟨tx,ty,s,b⟩ := link_data r nd u
  obtain ⟨_,tz,t,c⟩ := link_data r nd v
  have lx := tx.1.1
  have ly := ty.1.1
  have lz := tz.1.1
  by_cases eq : y=z
  · subst z
    refine .inl ⟨y,j,ty,t,?_⟩
    simp [gap,initialPrice,finalPrice] at l
    omega
  have n := (gap_bound ly lz c).2.1 eq
  have len : (j=6 ∧ y.length+z.length ≤ 19) ∨ (j=5 ∧ y.length+z.length = 16) := by
    unfold gap initialPrice finalPrice high at l
    rw [ite_eq_right eq] at l
    repeat' first | omega | split at l
  refine .inr ⟨x,y,z,k,j,tx,ty,tz,s,t,eq,?_,?_,len,a⟩
  · unfold debit initialPrice finalPrice high at a
    by_cases e : x=y
    · subst x;omega
    rw [ite_eq_right e] at a
    repeat' first | omega | split at a
  · unfold debit initialPrice finalPrice at a
    omega

theorem single_budget (r : Ready I L) (nd : I.Nodup) (no : ¬ Twin I) :
    Budget (L.filter looped) 71 := by
  have sub : ∀ w ∈ L.filter looped, Trail I w ∧ first w = lastV w := by
    intro w m
    obtain ⟨i,j⟩ := mem_filter.mp m
    exact ⟨trail_of_mem r nd i,of_decide_eq_true j⟩
  have long : ∀ A : Bag, (∀ w ∈ A, 13 < w.length) → Budget A 0 := by
    intro A
    induction A with
    | nil =>
      intro _
      exact Sections.nil.budget (by simp [Clean])
    | cons w A ih =>
      intro m
      have := m w (mem_cons_self ..)
      exact ((solo w).append (ih (fun _ j => m _ (mem_cons_of_mem _ j)))).weaken (by omega)
  by_cases q : ∃ w ∈ L.filter looped, w.length ≤ 13
  · obtain ⟨w,m,len⟩ := q
    obtain ⟨t,e⟩ := sub _ m
    obtain ⟨A,B,h⟩ := mem_iff_append.mp m
    have perm : (L.filter looped).Perm (w::(A++B)) := by rw [h];exact perm_middle
    have n := (perm.flatMap_right (windows 7)).nodup_iff.mp (closed_clean r.1 nd)
    rw [flatMap_cons,nodup_append] at n
    have p : Budget (A++B) 0 := by
      apply long
      intro v i
      obtain ⟨u,f⟩ := sub v (perm.mem_iff.mpr (mem_cons_of_mem _ i))
      apply Nat.lt_of_not_ge
      intro l
      apply no
      refine ⟨w,v,t,u,e,f,len,l,?_⟩
      rintro ⟨a,j,k⟩
      exact n.2.2 _ j _ (mem_flatMap.mpr ⟨_,i,k⟩) rfl
    have := t.1
    exact (((solo w).append p).perm perm.symm).weaken (by omega)
  exact (long _ (fun w i => Nat.lt_of_not_ge (fun k => q ⟨w,i,k⟩))).weaken (by decide)

theorem input_obstruction (b : Beats I opt g) : Twin I ∨ LocalPattern I := by
  by_cases p : Twin I
  · exact .inl p
  have ⟨nd,u,_,s,_⟩ := b
  obtain ⟨L,r,t⟩ := split_any nd u s
  exact .inr (local_of_cascade r nd (cascade_needed b r t (single_budget r nd p) (by decide)))

def Routed (I : Bag) := Broader I ∨ (¬ Twin I ∧ ¬ LocalPattern I) ∨
  ∀ L, Ready I L → Cleared L ∨
    ∃ d tax K, Sections (L.filter looped) d ∧ K ≤ 103 ∧
      d + (pay tax L : Int) + (K : Nat) ≤ 103 ∧ ∀ x n, Walk L tax x n → n ≤ K

theorem routed_exact : Exact8 Routed 25 12 := by
  apply Eight.sharp_class
  · intro r _
    left;left;left
    intro L d
    have p := palette_structured (Eight.family_clean r) (Eight.input_mem r)
    exact .inl ⟨p.1,p.2 L d⟩
  intro I opt g nd u s c run
  rcases s with q|⟨a,t⟩|q
  · exact broader_exact.1 I opt g nd u q c run
  · exact Nat.le_of_not_gt (fun h => (input_obstruction (I:=I) (opt:=opt) (g:=g)
      ⟨nd,u,c,run,h⟩).elim a t)
  obtain ⟨L,r,t⟩ := split_any nd u run
  rcases q L r with e|⟨d,tax,K,w,l,p,f⟩
  · exact cleared_bound r nd c (long_opt run u c) t e
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨x,n,i,j⟩ := obstruction ⟨nd,u,c,run,h⟩ r t (w.budget (closed_clean r.1 nd)) l p
  exact Nat.not_le.mpr j (f x n i)
end Overlap.Stars.Exchange
