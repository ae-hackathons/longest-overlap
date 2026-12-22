import LengthEight.SharpOrder
open List
namespace Overlap.Ordered
variable {I J A B C D : Bag} {x y : W}

def exitWord : Bag → W
  | [] => []
  | [x] => x
  | _::y::L => exitWord (y::L)

def link (A B : Bag) := ov (exitWord A) (B.headD [])

theorem exit_append (A : Bag) (n : B ≠ []) : exitWord (A++B) = exitWord B := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    cases A with
    | nil => cases B with
             | nil => contradiction
             | cons => rfl
    | cons => exact ih

theorem link_left (A C : Bag) (n : B ≠ []) : link (A++B) C = link B C := by
  rw [link,exit_append A n];rfl

theorem link_right (A C : Bag) (n : B ≠ []) : link A (B++C) = link A B := by
  cases B with
  | nil => contradiction
  | cons => rfl

theorem gain_append (m : A ≠ []) (n : B ≠ []) :
    gain (A++B) = gain A + gain B + link A B := by
  induction A with
  | nil => contradiction
  | cons x A ih =>
    cases A with
    | nil =>
      cases B with
      | nil => contradiction
      | cons y B => simp [gain,sumPath,link,exitWord,Nat.add_comm]
    | cons y A =>
      specialize ih (by simp)
      change ov x y + gain ((y::A)++B) = ov x y + gain (y::A) + gain B + link (y::A) B
      omega

theorem compare_order (p : Best I A) (r : A.Perm B) : gain B ≤ gain A :=
  p.2 _ (p.1.trans r)

theorem rotate_bound (p : Best I (A++B)) (a : A ≠ []) (b : B ≠ []) :
    link B A ≤ link A B := by
  have := compare_order p perm_append_comm
  rw [gain_append a b,gain_append b a] at this
  omega

theorem skip_bound (p : Best I (A++(B++C))) (a : A ≠ []) (b : B ≠ []) (c : C ≠ []) :
    link A C + max (link C B) (link B A) ≤ link A B + link B C := by
  have f := compare_order p (perm_append_comm.append_left A)
  have g := compare_order p (perm_append_comm_assoc A B C)
  have e : B++C ≠ [] := by simp [b]
  have i : C++B ≠ [] := by simp [c]
  have j : A++C ≠ [] := by simp [a]
  rw [gain_append a e,gain_append b c,link_right _ _ b,
      gain_append a i,gain_append c b,link_right _ _ c] at f
  rw [gain_append a e,gain_append b c,link_right _ _ b,
      gain_append b j,gain_append a c,link_right _ _ a] at g
  omega

theorem triple_bound (p : Best I (A++(B++(C++D)))) (a : A ≠ []) (b : B ≠ []) (c : C ≠ [])
    (d : D ≠ []) :
    link A C + link C B + link B D ≤ link A B + link B C + link C D := by
  have h := compare_order p ((perm_append_comm_assoc B C D).append_left A)
  have t (X Y : Bag) (u : X ≠ []) (v : Y ≠ []) :
      gain (A++(X++(Y++D))) = gain A + (gain X + (gain Y + gain D + link Y D) +
        link X Y) + link A X := by
    rw [gain_append a (by simp [u]),link_right _ _ u,gain_append u (by simp [v]),
        link_right _ _ v,gain_append v d]
  rw [t B C b c,t C B c b] at h
  omega

def Apart (x y : W) (J : Bag) := ∃ A B C : Bag, J=A++(B++C) ∧ A ≠ [] ∧ B ≠ [] ∧ C ≠ [] ∧
    exitWord A=x ∧ C.headD []=y

theorem last_member (n : A ≠ []) : exitWord A ∈ A := by
  induction A with
  | nil => contradiction
  | cons x A ih =>
    cases A with
    | nil => exact mem_cons_self ..
    | cons => exact mem_cons_of_mem _ (ih (by simp))

theorem head_member (n : A ≠ []) : A.headD [] ∈ A := by
  cases A with
  | nil => contradiction
  | cons => exact mem_cons_self ..

theorem forced (p : Best I J) (nd : I.Nodup)
    (h : ∀ z ∈ I, z ≠ y → ∀ w ∈ I, w ≠ x → ov x z + ov w y < ov x y) :
    ¬ Apart x y J := by
  rintro ⟨A,B,C,rfl,a,b,c,rfl,rfl⟩
  have n := p.1.nodup_iff.mp nd
  have t := skip_bound p a b c
  have m : B ⊆ I := fun z i => p.1.mem_iff.mpr (by simp [i])
  have u : B.headD [] ≠ C.headD [] := by
    intro e
    have := head_member b
    rw [e] at this
    exact (nodup_append.mp (nodup_append.mp n).2.1).2.2 _ this _ (head_member c) rfl
  have v : exitWord B ≠ exitWord A := by
    intro e
    have := last_member b
    rw [e] at this
    exact (nodup_append.mp n).2.2 _ (last_member a) _ (mem_append_left _ this) rfl
  have := h _ (m (head_member b)) u _ (m (last_member b)) v
  unfold link at t;omega
end Overlap.Ordered
