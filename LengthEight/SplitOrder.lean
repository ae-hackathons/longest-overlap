import LengthEight.ZeroSplit
open List
namespace Overlap.Ordered
open Stars Stars.Passage
variable {A B I J : Bag} {x y g opt : W} {f : W → Bool}

theorem grow (x : W) (J : Bag) : gain J ≤ gain (x::J) := by
  cases J <;> simp [gain,sumPath]

def ColorZero (f : W → Bool) (J : Bag) :=
  ∀ x ∈ J, ∀ y ∈ J, f x ≠ f y → ov x y = 0

theorem slice_gain (h : ColorZero f J) :
    gain J ≤ gain (J.filter f) + gain (J.filter (fun x => !f x)) := by
  induction J with
  | nil => simp [gain,sumPath]
  | cons x J ih =>
    cases J with
    | nil => cases a : f x <;> simp [a,gain,sumPath]
    | cons y J =>
      have e := h x (mem_cons_self ..) y (by simp)
      specialize ih (fun _ m _ n => h _ (mem_cons_of_mem _ m) _ (mem_cons_of_mem _ n))
      have i := grow x (J.filter f)
      have j := grow x (J.filter (fun x => !f x))
      cases a : f x <;> cases b : f y <;>
        simp [gain,sumPath,a,b] at e ih i j ⊢ <;> omega

theorem split_best (nd : I.Nodup) (u : Uniform I) (p : I.Perm (A++B)) (c : Cross A B)
    (r : Best I J) (ha : Best A A) (hb : Best B B) :
    gain J ≤ gain A + gain B := by
  let f := fun x => decide (x ∈ A)
  have s := nodup_append.mp (p.nodup_iff.mp nd)
  have i : ∀ x ∈ A, f x = true := fun _ m => decide_eq_true m
  have j : ∀ y ∈ B, f y = false := fun y m =>
    decide_eq_false (fun k => s.2.2 y k y m rfl)
  have v := p.symm.trans r.1
  have a : A.Perm (J.filter f) := by
    have t := v.filter f
    rw [filter_append,filter_eq_self.mpr i,
        filter_eq_nil_iff.mpr (fun y m => by simp [j y m]),append_nil] at t
    exact t
  have b : B.Perm (J.filter (fun x => !f x)) := by
    have t := v.filter (fun x => !f x)
    rw [filter_append,filter_eq_nil_iff.mpr (fun x m => by simp [i x m]),
        filter_eq_self.mpr (fun y m => by simp [j y m]),nil_append] at t
    exact t
  have k : ColorZero f J := by
    intro x m y n e
    obtain ⟨_,w,g,h,l⟩ := overlap (u _ (r.1.mem_iff.mpr m)) (u _ (r.1.mem_iff.mpr n))
    have d : Bound 0 x y := by
      rcases mem_append.mp (v.mem_iff.mpr m) with z|z <;>
        rcases mem_append.mp (v.mem_iff.mpr n) with w|w
      · exact (e ((i _ z).trans (i _ w).symm)).elim
      · exact (c _ z _ w).1
      · exact (c _ w _ z).2
      exact (e ((j _ z).trans (j _ w).symm)).elim
    have := d _ g h;omega
  exact Nat.le_trans (slice_gain k) (Nat.add_le_add (ha.2 _ a) (hb.2 _ b))

theorem gain_cat (A B : Bag) : gain A + gain B ≤ gain (A++B) := by
  by_cases a : A = []
  · simp [a,gain,sumPath]
  by_cases b : B = []
  · simp [b,gain,sumPath]
  rw [gain_append a b];omega

theorem opt_split (nd : I.Nodup) (u : Uniform I) (p : I.Perm (A++B)) (c : Cross A B)
    (r : Minimum I opt) :
    ∃ x y, Minimum A x ∧ Minimum B y ∧ opt.length = x.length+y.length := by
  have s := nodup_append.mp (p.nodup_iff.mp nd)
  have a : Uniform A := fun _ m => move_uniform u p _ (mem_append_left _ m)
  have b : Uniform B := fun _ m => move_uniform u p _ (mem_append_right _ m)
  obtain ⟨X,h⟩ := best_exists s.1 a
  obtain ⟨Y,k⟩ := best_exists s.2.1 b
  obtain ⟨J,t⟩ := best_exists nd u
  obtain ⟨x,f,e⟩ := realize_best s.1 a h
  obtain ⟨y,g,d⟩ := realize_best s.2.1 b k
  have z := p.trans (h.1.append k.1)
  have v : Cross X Y := fun _ i _ j => c _ (h.1.mem_iff.mpr i) _ (k.1.mem_iff.mpr j)
  have m := split_best nd u z v t ⟨.refl _,fun _ q => h.2 _ (h.1.trans q)⟩
    ⟨.refl _,fun _ q => k.2 _ (k.1.trans q)⟩
  have l := p.length_eq
  rw [length_append] at l
  have := best_length nd u r.1 t
  have w := r.2 (x++y) (by
    intro z i
    rcases mem_append.mp (p.mem_iff.mp i) with j|j
    · exact (f.1 _ j).trans (prefix_append ..).isInfix
    exact (g.1 _ j).trans (suffix_append ..).isInfix)
  rw [length_append] at w
  exact ⟨x,y,f,g,by omega⟩
end Overlap.Ordered
