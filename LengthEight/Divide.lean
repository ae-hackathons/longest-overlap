import LengthEight.Charging
open List
namespace Overlap.Stars.Passage
variable {A B I L M : Bag} {x y z a v b opt g : W} {f : W → Bool}

def shade (f : W → Bool) (x : W) := f (x.take 6)
def pale (f : W → Bool) (x : W) := !(shade f x)
def Mono (f : W → Bool) (x : W) := ∀ z : W, z.length = 6 → z <:+: x → f z = shade f x

theorem inside (h : 6 ≤ v.length) (l : z.length = 6) (i : z <:+: a++v++b) :
    z <:+: a++v ∨ z <:+: v++b := by
  obtain ⟨r,t,u⟩ := i
  by_cases k : r.length ≤ a.length
  · left
    have q := congrArg (take (r.length+6)) u
    rw [take_append_of_le_length (by simp;omega : r.length+6 ≤ (r++z).length),
      take_of_length_le (by simp;omega : (r++z).length ≤ r.length+6),
      take_append_of_le_length (by simp;omega : r.length+6 ≤ (a++v).length)] at q
    exact (suffix_append r z).isInfix.trans (q.symm ▸ (take_prefix (r.length+6) (a++v)).isInfix)
  right
  have q := congrArg (drop a.length) u
  rw [append_assoc a v b,drop_left,append_assoc,drop_append_of_le_length (by omega)] at q
  exact ⟨_,t,by rw [append_assoc];exact q⟩

theorem tint (l : 6 ≤ v.length) (p : Mono f (a++v)) (q : Mono f (v++b)) :
    shade f (a++v) = shade f (v++b) ∧ shade f (a++v++b) = shade f (a++v) ∧
    Mono f (a++v++b) := by
  have i := (take_prefix 6 v).isInfix
  have k : (v.take 6).length = 6 := by simp [l]
  have e := (p _ k (i.trans (suffix_append ..).isInfix)).symm.trans
    (q _ k (i.trans (prefix_append ..).isInfix))
  have m : shade f (a++v++b) = shade f (a++v) := by
    unfold shade;rw [take_append_of_le_length (by simp;omega)]
  refine ⟨e,m,?_⟩
  intro z h u
  rw [m]
  rcases inside l h u with w|w
  · exact p _ h w
  exact (q _ h w).trans e.symm

def Split (f : W → Bool) (I B L : Bag) :=
  (∀ w ∈ L, Mono f w) ∧ State I (L.filter (shade f)) ∧ Run B (L.filter (pale f))

theorem split_stage (run : Run L M) (s : Split f I B L) :
    Split f I B M ∨ ∃ J, Split f I B J ∧ MaxAt 5 J ∧ Run J M := by
  induction run with
  | reorder p =>
    obtain ⟨h,t,r⟩ := s
    have u := p.filter (shade f)
    have q := u.flatMap_right (windows 7)
    exact .inl ⟨fun _ m => h _ (p.mem_iff.mpr m),
      ⟨q.nodup_iff.mp t.clean,fun _ m => q.mem_iff.mp (t.covers m),
      fun _ m => t.tiles _ (u.mem_iff.mpr m),(u.pairwise_iff (fun t => ⟨t.2,t.1⟩)).mp t.m⟩,
      .trans r (.reorder (p.filter _))⟩
  | trans _ t ih jh =>
    rcases ih s with r|⟨J,w,m,h⟩
    · exact jh r
    exact .inr ⟨J,w,m,.trans h t⟩
  | join a v b T m =>
    by_cases l : 6 ≤ v.length
    · obtain ⟨h,t,r⟩ := s
      obtain ⟨e,u,w⟩ := tint l (h _ (mem_cons_self ..)) (h _ (mem_cons_of_mem _ (mem_cons_self ..)))
      refine .inl ⟨?_,?_⟩
      · intro y j
        rcases mem_cons.mp j with rfl|j
        · exact w
        exact h _ (by simp [j])
      cases g : shade f (a++v)
      · have d := m.filter (pale f)
        simp only [filter_cons,pale,u,←e,g,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at r t d ⊢
        exact ⟨t,.trans r (.join a v b _ d)⟩
      have d := t.m
      simp only [filter_cons,pale,u,←e,g,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at r t d ⊢
      have := ((pairwise_cons.mp d).1 _ (mem_cons_self ..)).1 v (suffix_append ..) (prefix_append ..)
      exact ⟨join_state t (by omega),r⟩
    refine .inr ⟨_,s,?_,.join a v b T m⟩
    apply Pairwise.imp _ m
    intro i j f
    exact ⟨fun _ l r => Nat.le_trans (f.1 _ l r) (by omega),fun _ l r => Nat.le_trans (f.2 _ l r) (by omega)⟩

theorem split_finish (run : Run L [g]) (s : Split f I B L) :
    ∃ J, Split f I B J ∧ MaxAt 5 J ∧ Run J [g] := by
  rcases split_stage run s with t|t
  · exact ⟨_,t,pairwise_singleton ..,.reorder (Perm.refl _)⟩
  exact t

def Allow (B : Bag) (n d : Nat) :=
  ∀ T : List Account, T.map Account.word = B → T.Pairwise Safe →
    12*letters T ≤ 25*n + 6*total Account.cost T + d

theorem Allow.run {n d : Nat} (h : Allow B n d) (r : Run B M) : Allow M n d := by
  induction r with
  | reorder p =>
    intro T e s
    obtain ⟨U,m,t⟩ := perm_lift (T:=T) (p.trans (by rw [e]))
    have f := h U m ((t.pairwise_iff Safe.symm).mpr s)
    unfold letters at *
    rwa [total_perm _ t,total_perm _ t] at f
  | trans _ _ i j => exact j (i h)
  | join a v b L m =>
    intro T e s
    cases T with
    | nil => contradiction
    | cons c T =>
      obtain ⟨w,l,k⟩ := c
      obtain ⟨eq,f⟩ := cons.inj e
      change w = _ at eq
      subst w L
      obtain ⟨t,g⟩ := pairwise_cons.mp s
      obtain ⟨j,o⟩ := pairwise_cons.mp m
      obtain ⟨p,_⟩ := pairwise_cons.mp o
      have u := j _ (mem_cons_self ..)
      have aux := fun c (i : c ∈ T) => children (t c i)
        (j _ (mem_cons_of_mem _ (mem_map_of_mem i))) (p _ (mem_map_of_mem i))
      have z := h (⟨a++v,l,v.length⟩ :: ⟨v++b,v.length,k⟩ :: T) rfl
        (pairwise_cons.mpr ⟨by
          intro c i
          rcases mem_cons.mp i with rfl|i
          · constructor
            · intro w s p;have := u.1 w s p;simp only [cap];omega
            · intro w s p;have := u.2 w s p;simp only [cap];omega
          exact (aux c i).1,pairwise_cons.mpr ⟨fun c i => (aux c i).2,g⟩⟩)
      simp only [letters,total,map_cons,sum_cons,Account.cost,length_append] at z ⊢
      omega
end Overlap.Stars.Passage
