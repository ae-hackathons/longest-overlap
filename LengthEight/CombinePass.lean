import LengthEight.Divide
open List
namespace Overlap.Stars.Passage
variable {P Q I L B J A : Bag} {T : List Account} {opt g : W} {f : W → Bool}

def Across (P Q : Bag) := ∀ x ∈ P, ∀ y ∈ Q, Both 5 x y

theorem add_label {S : List Label} (p : Valid S)
    (e : ∀ x, x ∈ P ↔ x ∈ S.flatMap Label.words) (r : Across P Q) (q : Q ≠ []) :
    Valid (⟨Q,29,29⟩::S) := by
  constructor
  · intro a i
    rcases mem_cons.mp i with rfl|i
    · exact ⟨q,by simp,by simp⟩
    exact p.1 _ i
  apply pairwise_cons.mpr
  refine ⟨?_,p.2⟩
  intro a i
  obtain ⟨_,h,k⟩ := p.1 _ i
  have u : ∀ x ∈ a.words, x ∈ P := fun _ m => (e _).mpr (mem_flatMap.mpr ⟨_,i,m⟩)
  constructor
  · intro y j x m z t w
    have := (r _ (u _ m) _ j).2 _ t w
    dsimp only
    omega
  intro x m y j z t w
  have := (r _ (u _ m) _ j).1 _ t w
  dsimp only
  omega

theorem collect (nd : I.Nodup) (un : ∀ x ∈ I, x.length = 8) (c : Covers I opt)
    (ne : I ≠ []) (a : I.Perm (P++Q)) (r : Across P Q)
    (s : State P (T.map Account.word)) (q : MaxAt 5 (T.map Account.word))
    (pair : T.Pairwise Safe) :
    12*letters T + 104 + (if Q=[] then 0 else 29) ≤
    25*opt.length - 25*Q.length + 6*total Account.cost T := by
  have h := real_valid s q pair
  have e := real_eq s
  have x := count P T
  have y := sub_real (I:=P) s.clean
  have l := a.length_eq
  rw [length_append] at l
  split
  next z =>
    subst Q
    have m : ∀ w, w ∈ I ↔ w ∈ (T.map (label P)).flatMap Label.words := by
      intro w
      rw [←e,a.mem_iff,append_nil]
    have := paid h nd un c m ne
    simp only [length_nil] at *
    omega
  next z =>
    have m : ∀ w, w ∈ I ↔ w ∈ (⟨Q,29,29⟩::T.map (label P)).flatMap Label.words := by
      intro w
      simp only [flatMap_cons,mem_append,←e,a.mem_iff]
      exact or_comm
    have k := paid (add_label h e r z) nd un c m ne
    rw [map_cons,sum_cons,show charge ⟨Q,29,29⟩ = 58 from rfl] at k
    omega

theorem mixed_bound (nd : I.Nodup) (u : ∀ x ∈ I, x.length = 8) (c : Covers I opt)
    (ne : I ≠ []) (a : I.Perm (P++Q)) (r : Across P Q)
    (start : Split f P B L) (run : Run L [g])
    (allow : Allow B Q.length (if Q=[] then 104 else 133)) :
    12*g.length ≤ 25*opt.length := by
  obtain ⟨J,⟨_,s,h⟩,m,t⟩ := split_finish run start
  have pp : (J.filter (shade f) ++ J.filter (pale f)).Perm J := filter_append_perm _ _
  obtain ⟨T,e,l,k⟩ := ledger (Run.trans (Run.reorder pp) t)
  obtain ⟨X,Y,rfl,i,j⟩ := split_words e
  obtain ⟨xx,yy,_⟩ := pairwise_append.mp l
  have sm := m.filter (shade f)
  rw [←i] at s sm
  have z := collect nd u c ne a r s sm xx
  have b := allow.run h Y j yy
  have v : I.length ≤ opt.length := by
    have q := sublen nd (show I ⊆ windows 7 opt from fun _ o => win_iff.mpr ⟨u _ o,c _ o⟩)
    rw [size] at q
    omega
  have w := a.length_eq
  rw [length_append] at w
  simp only [letters,total,map_append,sum_append] at k b z
  by_cases o : Q=[] <;> simp only [o,ite_true,ite_false,length_nil] at b z <;> omega

abbrev rawEdges (L : Bag) := L.flatMap (windows 7)

theorem residual_mix (nd : I.Nodup) (u : ∀ x ∈ I, x.length = 8) (c : Covers I opt)
    (ne : I ≠ []) (r : Ready I L) (run : Run L [g])
    (mono : ∀ w ∈ L, Mono f w)
    (reg : ∀ x ∈ rawEdges (L.filter (shade f)), Regular x)
    (allow : Allow (L.filter (pale f)) (rawEdges (L.filter (pale f))).length
      (if rawEdges (L.filter (pale f))=[] then 104 else 133)) :
    12*g.length ≤ 25*opt.length := by
  let P := rawEdges (L.filter (shade f))
  let Q := rawEdges (L.filter (pale f))
  have perm : I.Perm (P++Q) := by
    have t : (L.filter (shade f) ++ L.filter (pale f)).Perm L := filter_append_perm _ _
    have v := t.flatMap_right (windows 7)
    rw [flatMap_append] at v
    exact r.1.2.trans v.symm
  have nr : P.Nodup := (nodup_append.mp (perm.nodup_iff.mp nd)).1
  have h : Ready P (L.filter (shade f)) := ⟨⟨fun _ m => r.1.1 _ (mem_filter.mp m).1,
    Perm.refl _⟩,r.2.filter _⟩
  have sep : Across P Q := by
    intro x i y j
    obtain ⟨x',m,p⟩ := mem_flatMap.mp i
    obtain ⟨y',n,q⟩ := mem_flatMap.mp j
    obtain ⟨k,a⟩ := mem_filter.mp m
    obtain ⟨l,b⟩ := mem_filter.mp n
    have bound : ∀ z : W, z <:+: x → z <:+: y → z.length ≤ 5 := by
      intro z e t
      apply Nat.le_of_not_gt
      intro d
      have o : (z.take 6).length = 6 := by simp;omega
      have g := (take_prefix 6 z).isInfix
      have v := mono x' k _ o ((g.trans e).trans (win_iff.mp p).2)
      have w := mono y' l _ o ((g.trans t).trans (win_iff.mp q).2)
      unfold pale at b
      rw [←w,v,a] at b
      contradiction
    exact ⟨fun _ e t => bound _ e.isInfix t.isInfix,fun _ e t => bound _ t.isInfix e.isInfix⟩
  exact mixed_bound nd u c ne perm sep ⟨mono,initial_state nr h reg,.reorder (.refl _)⟩ run allow
end Overlap.Stars.Passage
