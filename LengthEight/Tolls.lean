import LengthEight.FivePass
open List
namespace Overlap.Stars.Passage
variable {I L : Bag} {A : List Label} {T : List Account} {opt g : W}

def Transition (a b : Label) :=
  ∀ x ∈ a.words, ∀ y ∈ b.words, ∀ u : W, u <:+ x → u <+: y →
    a.outCost + b.inCost + 50*u.length ≤ 350

def Valid (A : List Label) :=
  (∀ a ∈ A, a.words ≠ [] ∧ a.inCost ≤ 71 ∧ a.outCost ≤ 71) ∧
  A.Pairwise (fun a b => Transition a b ∧ Transition b a)

theorem different {a b : Label} (p : Transition a b) {x : W} (i : x ∈ a.words)
    (j : x ∈ b.words) (l : x.length = 8) : False := by
  have := p x i x j x (suffix_refl _) (prefix_refl _)
  omega

theorem passage {a b : Label} (p : Valid A) (i : a ∈ A) (j : b ∈ A)
    (ne : a ≠ b) : Transition a b := by
  have s := p.2
  clear p
  induction A with
  | nil => contradiction
  | cons z A ih =>
    obtain ⟨f,t⟩ := pairwise_cons.mp s
    rcases mem_cons.mp i with rfl|i₂
    · rcases mem_cons.mp j with rfl|j₂
      · contradiction
      exact (f _ j₂).1
    rcases mem_cons.mp j with rfl|j₂
    · exact (f _ i₂).2
    exact ih i₂ j₂ t

theorem paid (p : Valid A) (nd : I.Nodup) (u : ∀ x ∈ I, x.length = 8)
    (c : Covers I opt) (eq : ∀ x, x ∈ I ↔ x ∈ A.flatMap Label.words)
    (ne : I ≠ []) : 50*I.length + (A.map charge).sum + 208 ≤ 50*opt.length := by
  classical
  have pick (x : W) : ∃ a : Label, x ∈ I → a ∈ A ∧ x ∈ a.words := by
    by_cases m : x ∈ I
    · obtain ⟨a,k,t⟩ := mem_flatMap.mp ((eq _).mp m)
      exact ⟨a,fun _ => ⟨k,t⟩⟩
    exact ⟨⟨[],0,0⟩,fun i => False.elim (m i)⟩
  let F := fun x => Classical.choose (pick x)
  have spec : ∀ x ∈ I, F x ∈ A ∧ x ∈ (F x).words :=
    fun x => Classical.choose_spec (pick x)
  have ok : Rates 50 71 F I := by
    refine ⟨fun x m => (p.1 _ (spec x m).1).2,?_⟩
    intro x m y n h
    exact passage p (spec x m).1 (spec y n).1 h x (spec x m).2 y (spec y n).2
  suffices A.Nodup ∧ A ⊆ I.map F by
    obtain ⟨w,t,i,j⟩ := cover_walk (by decide : 71+71 ≤ 50*7) ok nd u c this.1 this.2 ne
    have := t.length_le
    have := (ok.1 _ i).1
    omega
  constructor
  · apply Pairwise.imp_of_mem _ p.2
    rintro a b i _ h rfl
    obtain ⟨x,m⟩ := exists_mem_of_ne_nil _ (p.1 a i).1
    exact different h.1 m m (u x ((eq x).mpr (mem_flatMap.mpr ⟨_,i,m⟩)))
  intro a i
  obtain ⟨x,m⟩ := exists_mem_of_ne_nil _ (p.1 a i).1
  have l := (eq x).mpr (mem_flatMap.mpr ⟨_,i,m⟩)
  obtain ⟨j,v⟩ := spec x l
  refine mem_map.mpr ⟨_,l,?_⟩
  by_cases h : F x = a
  · exact h
  exact False.elim (different (passage p j i h) v m (u x l))

def label (I : Bag) (a : Account) : Label := ⟨real I a.word,bill I a,bill I a⟩

theorem disjoint (n : Clean 7 L) : L.Pairwise (fun x y => ¬ CommonEdge x y) := by
  unfold Clean at n
  induction L with
  | nil => exact .nil
  | cons w L ih =>
    rw [flatMap_cons,nodup_append] at n
    refine pairwise_cons.mpr ⟨?_,ih n.2.1⟩
    rintro y m ⟨x,i,j⟩
    exact n.2.2 x i x (mem_flatMap.mpr ⟨_,m,j⟩) rfl

theorem real_valid (s : State I (T.map Account.word)) (q : MaxAt 5 (T.map Account.word))
    (f : T.Pairwise Safe) : Valid (T.map (label I)) := by
  have t : ∀ a ∈ T, Tile I a.word := fun a m => s.tiles _ (mem_map_of_mem m)
  constructor
  · intro r i
    obtain ⟨a,m,rfl⟩ := mem_map.mp i
    have h := (base_cost (t a m)).1
    have l := bill_bound (a:=a) (t a m)
    simp only [label]
    exact ⟨ne_nil_of_length_pos h,by omega,by omega⟩
  apply pairwise_map.mpr
  have z : (T.map Account.word).Pairwise (fun x y => Both 5 x y ∧ ¬ CommonEdge x y) := by
    apply pairwise_iff_forall_sublist.mpr
    exact fun m => ⟨pairwise_iff_forall_sublist.mp q m,pairwise_iff_forall_sublist.mp (disjoint s.clean) m⟩
  have aux := pairwise_map.mp z
  apply Pairwise.imp_of_mem _ (together f aux)
  intro a b i j h
  obtain ⟨e,k,n⟩ := h
  exact ⟨fun _ m _ l _ u v => crossing (t a i) (t b j) e k n m l u v,
    fun _ m _ l _ u v => crossing (t b j) (t a i) e.symm ⟨k.2,k.1⟩
      (fun ⟨z,g,f⟩ => n ⟨z,f,g⟩) m l u v⟩

theorem real_eq (s : State I (T.map Account.word)) :
    ∀ x, x ∈ I ↔ x ∈ (T.map (label I)).flatMap Label.words := by
  intro x
  constructor
  · intro m
    obtain ⟨w,k,l⟩ := mem_flatMap.mp (s.covers m)
    obtain ⟨a,i,rfl⟩ := mem_map.mp k
    exact mem_flatMap.mpr ⟨_,mem_map_of_mem i,mem_filter.mpr ⟨l,decide_eq_true m⟩⟩
  intro m
  obtain ⟨w,k,l⟩ := mem_flatMap.mp m
  obtain ⟨a,i,rfl⟩ := mem_map.mp k
  exact of_decide_eq_true (mem_filter.mp l).2

theorem count (I : Bag) (T : List Account) :
    24*letters T ≤ 50*((T.map Account.word).flatMap (real I)).length +
      12*total Account.cost T + ((T.map (label I)).map charge).sum := by
  induction T with
  | nil => simp [letters,total]
  | cons a T ih =>
    simp only [letters,total,map_cons,flatMap_cons,length_append,sum_cons] at ih ⊢
    have : charge (label I a) = 2*(12*a.word.length - (25*(real I a.word).length + 6*a.cost)) := by
      simp [charge,label,bill,Nat.two_mul]
    omega

theorem sub_real (n : Clean 7 L) : (L.flatMap (real I)).length ≤ I.length := by
  have e : L.flatMap (real I) = (L.flatMap (windows 7)).filter (fun x => decide (x ∈ I)) := by
    clear n
    induction L with
    | nil => rfl
    | cons a L ih => simp only [flatMap_cons,filter_append,ih];rfl
  rw [e]
  exact sublen (n.filter _) (fun _ m => of_decide_eq_true (mem_filter.mp m).2)

theorem regular_bound (nd : I.Nodup) (u : ∀ x ∈ I, x.length = 8)
    (reg : ∀ x ∈ I, Regular x) (c : Covers I opt) (run : Run I [g]) :
    12*g.length + 104 ≤ 25*opt.length := by
  have n : I ≠ [] := by
    intro eq
    subst I
    have := long_opt (opt:=[]) run u (by simp [Covers])
    contradiction
  obtain ⟨L,s,q,t⟩ := split_regular nd u reg run
  obtain ⟨T,rfl,h,w⟩ := ledger t
  have p := paid (real_valid s q h) nd u c (real_eq s) n
  have f := count I T
  have := sub_real (I:=I) s.clean
  unfold letters at f
  omega
end Overlap.Stars.Passage
