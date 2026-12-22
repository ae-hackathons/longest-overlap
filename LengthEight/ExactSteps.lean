import LengthEight.PathSlack
open List
namespace Overlap.Ordered
variable {I J K : Bag} {x y v w opt g : W}

/-- Exact occurrence positions. The next start is determined, including when
    a different part of the cover has an extra copy of one word. -/
inductive Tight : Bag → W → Prop where
  | one (x : W) : Tight [x] x
  | cons {x y v : W} {I : Bag} (p : x <+: v)
      (t : Tight (y::I) (v.drop (8-ov x y))) : Tight (x::y::I) v

theorem Tight.head (t : Tight (x::J) v) : x <+: v := by
  cases t with
  | one => exact prefix_refl _
  | cons p _ => exact p

theorem tight_from_visits (u : Uniform J) (t : Visits J v)
    (e : v.length + gain J = 8*J.length) : Tight J v := by
  suffices v.length + gain J = 8*J.length → Tight J v from this e
  clear e
  suffices 8*J.length ≤ v.length + gain J ∧
      (v.length + gain J = 8*J.length → Tight J v) from this.2
  induction t with
  | @last v l =>
    constructor
    · simp;omega
    intro a
    simp [gain,sumPath] at a
    rw [take_of_length_le (by omega : v.length ≤ 8)]
    exact .one _
  | @step I v w l s t ih =>
    have b : Uniform I := fun _ m => u _ (mem_cons_of_mem _ m)
    obtain ⟨i,j⟩ := ih b
    obtain ⟨y,K,d,f⟩ : ∃ y K, I = y::K ∧ y = w.take 8 := by
      cases t <;> exact ⟨_,_,rfl,rfl⟩
    subst I
    have k := advance (x:=v.take 8) rfl (u _ (mem_cons_self ..)) s f
    simp only [gain,sumPath,length_cons] at i ⊢
    refine ⟨by omega,?_⟩
    intro e
    have a : w = v.drop (8 - ov (v.take 8) y) := by
      obtain ⟨r,h⟩ := s
      have m := congrArg length h
      rw [length_append,length_drop] at m
      have q : 8 - ov (v.take 8) y = 1+r.length := by omega
      rw [q,←drop_drop,←h,drop_left]
    refine .cons (take_prefix ..) ?_
    rw [←a]
    apply j
    simp only [gain,length_cons]
    omega

theorem every_optimum (nd : I.Nodup) (u : Uniform I) (m : Minimum I opt) (ne : I ≠ []) :
    ∃ J, Best I J ∧ Tight J opt := by
  obtain ⟨J,p,t,e⟩ := optimum_order nd u m ne
  rw [p.1.length_eq] at e
  exact ⟨J,p,tight_from_visits (move_uniform u p.1) t e⟩

theorem realize_tight (u : Uniform (x::J)) :
    ∃ w, Tight (x::J) w ∧ Covers (x::J) w ∧ w.length + gain (x::J) = 8*(x::J).length := by
  induction J generalizing x with
  | nil => exact ⟨_,.one x,by simp [Covers],by simp [gain,sumPath,u _ (mem_cons_self ..)]⟩
  | cons y J ih =>
    have t : Uniform (y::J) := fun _ m => u _ (mem_cons_of_mem _ m)
    obtain ⟨v,p,c,h⟩ := ih t
    have a := u _ (mem_cons_self ..)
    obtain ⟨_,z,⟨r,e⟩,q,d⟩ := overlap a (t _ (mem_cons_self ..))
    have f : x <+: r++v := by
      rw [←e]
      obtain ⟨b,s⟩ := q.trans p.head
      exact ⟨b,by rw [append_assoc,s]⟩
    have l := congrArg length e
    rw [length_append] at l
    refine ⟨r++v,.cons f ?_,?_,?_⟩
    · rw [show 8-ov x y = r.length by omega,drop_left]
      exact p
    · intro w m
      rcases mem_cons.mp m with rfl|m
      · exact f.isInfix
      exact (c _ m).trans (suffix_append r v).isInfix
    simp only [length_append,length_cons,gain,sumPath] at h ⊢
    omega

theorem every_best (nd : I.Nodup) (u : Uniform I) (ne : I ≠ []) (p : Best I J) :
    ∃ w, Minimum I w ∧ Tight J w := by
  cases J with
  | nil => exact False.elim (ne p.1.eq_nil)
  | cons x J =>
    obtain ⟨w,t,c,h⟩ := realize_tight (move_uniform u p.1)
    rw [←p.1.length_eq] at h
    refine ⟨w,⟨fun _ i => c _ (p.1.mem_iff.mp i),?_⟩,t⟩
    intro v cv
    have := best_length nd u cv p
    omega

theorem coexistence (nd : I.Nodup) (u : Uniform I) (ne : I ≠ []) (condition : Bag → Prop) :
    (∃ J, Best I J ∧ condition J) ↔
    ∃ w J, Minimum I w ∧ I.Perm J ∧ Tight J w ∧ condition J := by
  constructor
  · rintro ⟨J,p,h⟩
    obtain ⟨w,m,t⟩ := every_best nd u ne p
    exact ⟨w,J,m,p.1,t,h⟩
  rintro ⟨w,J,m,p,t,h⟩
  have eq : ∀ A v, Tight A v → Uniform A → v.length + gain A = 8*A.length := by
    intro A v a
    induction a with
    | one x => intro b;simp [gain,sumPath,b _ (mem_cons_self ..)]
    | @cons x y v A f k ih =>
      intro b
      have s := b _ (mem_cons_self ..)
      have z := (overlap s (b _ (mem_cons_of_mem _ (mem_cons_self ..)))).1
      have := f.length_le
      specialize ih (fun _ i => b _ (mem_cons_of_mem _ i))
      simp only [length_drop,gain,sumPath,length_cons] at ih ⊢
      omega
  have r := eq _ _ t (move_uniform u p)
  rw [←p.length_eq] at r
  refine ⟨J,⟨p,?_⟩,h⟩
  intro K q
  obtain ⟨v,c,e⟩ := spell (move_uniform u q)
  have := m.2 v (fun _ i => c _ (q.mem_iff.mp i))
  rw [←q.length_eq] at e
  omega
end Overlap.Ordered
