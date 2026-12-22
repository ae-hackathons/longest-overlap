import LengthEight.Districts
open List
namespace Overlap.Stars.Passage
variable {I : Bag} {x y v w : W}

theorem skip (nd : I.Nodup) (u : ∀ x ∈ I, x.length = 8) (c : Covers I v) :
    Covers (I.erase (v.take 8)) (v.drop 1) := by
  intro y m
  have i : y ∈ I := erase_subset m
  obtain ⟨p,q,e⟩ := c y i
  cases p with
  | nil =>
    have f : v.take 8 = y := by
      rw [←e,nil_append,take_append_of_le_length (by rw [u _ i];exact Nat.le_refl _),←u _ i,take_length]
    rw [f] at m
    -- distinctness is required for removing the first visit
    exact False.elim (nd.not_mem_erase m)
  | cons a p =>
    rw [←e,cons_append,cons_append,drop_one]
    exact ⟨p,q,rfl⟩

structure Label where
  words : Bag
  inCost : Nat
  outCost : Nat
  deriving DecidableEq

def charge (a : Label) := a.inCost + a.outCost

def Rates (R K : Nat) (F : W → Label) (I : Bag) :=
  (∀ x ∈ I, (F x).inCost ≤ K ∧ (F x).outCost ≤ K) ∧
  ∀ x ∈ I, ∀ y ∈ I, F x ≠ F y → ∀ u : W, u <:+ x → u <+: y →
    (F x).outCost + (F y).inCost + R*u.length ≤ R*7

abbrev Compatible := Rates 50 142
variable {R K : Nat} {F : W → Label} {A : List Label}

theorem reorder {S T : List Label} (p : S.Perm T) :
    (S.map charge).sum = (T.map charge).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp;omega
  | trans _ _ i j => exact i.trans j

theorem single_out (small : K+K ≤ R*7) (h : Rates R K F I) (i : x ∈ I) (j : y ∈ I)
    (e : x = v.take 8) (l : x.length = 8) (_b : y.length = 8)
    (p : w <:+ v.drop 1) (t : y = w.take 8) (ne : F x ≠ F y) :
    (F x).outCost + (F y).inCost + R*(w.length+1) ≤ R*v.length := by
  have a := (h.1 _ i).2
  have d := (h.1 _ j).1
  obtain ⟨z,f⟩ := p
  have len := congrArg length f
  rw [length_append,length_drop] at len
  have m := (show x <+: v by rw [e];exact take_prefix ..).length_le
  by_cases k : z.length ≥ 7
  · have ht := Nat.mul_le_mul_left R (show w.length+1+7 ≤ v.length by omega)
    rw [Nat.mul_add R _ 7] at ht
    omega
  have g : x.drop (z.length+1) <+: y := by
    rw [e,drop_take,show z.length+1 = 1+z.length by omega,←drop_drop,←f,drop_left,t]
    rw [←Nat.min_eq_left (show 8-(1+z.length) ≤ 8 by omega),←take_take]
    exact take_prefix ..
  have := h.2 x i y j ne _ (drop_suffix ..) g
  rw [length_drop] at this
  have ht := Nat.mul_le_mul_left R (show v.length+(x.length-(z.length+1)) ≥ w.length+1+7 by omega)
  rw [Nat.mul_add R v.length,Nat.mul_add R (w.length+1)] at ht
  omega

theorem cover_walk (small : K+K ≤ R*7) (h : Rates R K F I) (nd : I.Nodup) (u : ∀ x ∈ I, x.length = 8)
    (c : Covers I v) (an : A.Nodup) (sub : A ⊆ I.map F) (ne : I ≠ []) :
    ∃ w : W, w <:+ v ∧ w.take 8 ∈ I ∧
      R*I.length + (A.map charge).sum + R*7 ≤ R*w.length + (F (w.take 8)).inCost + K := by
  generalize el : v.length = n
  induction n using Nat.strongRecOn generalizing v I A with
  | ind n ih =>
    subst n
    obtain ⟨z,m⟩ := exists_mem_of_ne_nil _ ne
    have vl := (c _ m).length_le
    rw [u _ m] at vl
    let x := v.take 8
    let J := I.erase x
    have sl : (v.drop 1).length < v.length := by simp;omega
    have q : Covers J (v.drop 1) := skip nd u c
    by_cases i : x ∈ I
    · let B := if F x ∈ J.map F then A else A.erase (F x)
      have b : B.Nodup := by unfold B;split;exact an;exact an.erase _
      have s : B ⊆ J.map F := by
        intro a ma
        have ma' : a ∈ A := by unfold B at ma;split at ma;exact ma;exact erase_subset ma
        obtain ⟨y,j,rfl⟩ := mem_map.mp (sub ma')
        by_cases eq : y = x
        · subst y
          by_cases p : F x ∈ J.map F
          · exact p
          rw [show B = _ from ite_eq_right p] at ma
          exact False.elim (an.not_mem_erase ma)
        exact mem_map_of_mem ((mem_erase_of_ne eq).mpr j)
      have loss : (A.map charge).sum ≤ (B.map charge).sum + charge (F x) := by
        unfold B
        split
        · omega
        by_cases f : F x ∈ A
        · have := reorder (perm_cons_erase f)
          rw [map_cons,sum_cons] at this
          omega
        rw [erase_of_not_mem f]
        omega
      have l : J.length + 1 = I.length := by unfold J;rw [length_erase_of_mem i];have := length_pos_of_mem i;omega
      refine ⟨v,suffix_refl _,i,?_⟩
      change _ ≤ _ + (F x).inCost + K
      have lm := congrArg (R*·) l
      rw [Nat.mul_succ] at lm
      by_cases r : J = []
      · have d : B = [] := eq_nil_iff_forall_not_mem.mpr (fun _ k => by have := s k;simp [r] at this)
        simp [d] at loss
        unfold charge at loss ⊢
        have := (h.1 x i).2
        simp [r] at l lm
        have ht := Nat.mul_le_mul_left R vl
        rw [show 8 = 7+1 from rfl,Nat.mul_succ] at ht
        omega
      have h' : Rates R K F J := ⟨fun _ a => h.1 _ (erase_subset a),
        fun _ a _ d => h.2 _ (erase_subset a) _ (erase_subset d)⟩
      obtain ⟨w,t,j,g⟩ := ih _ sl h' (nd.erase _) (fun _ a => u _ (erase_subset a)) q b s r rfl
      have := t.length_le
      rw [length_drop] at this
      have jump := Nat.mul_le_mul_left R (show w.length+1 ≤ v.length by omega)
      rw [Nat.mul_succ] at jump
      by_cases eq : F x = F (w.take 8)
      · have m' : F x ∈ J.map F := eq.symm ▸ mem_map_of_mem j
        rw [show B = A from ite_eq_left m',←eq] at g
        omega
      have k := single_out small h i (erase_subset j) rfl (u _ i) (u _ (erase_subset j)) t rfl eq
      rw [Nat.mul_succ] at k
      have idc : charge (F x) = (F x).inCost + (F x).outCost := rfl
      omega
    have e : J = I := erase_of_not_mem i
    rw [e] at q
    obtain ⟨w,a,d,g⟩ := ih _ sl h nd u q an sub ne rfl
    exact ⟨w,a.trans (drop_suffix ..),d,g⟩

theorem cover_cost (h : Compatible F I) (nd : I.Nodup) (u : ∀ x ∈ I, x.length = 8)
    (c : Covers I v) (an : A.Nodup) (sub : A ⊆ I.map F) (ne : I ≠ []) :
    50*I.length + (A.map charge).sum + 66 ≤ 50*v.length := by
  obtain ⟨w,t,mem,k⟩ := cover_walk (by decide : 142+142 ≤ 50*7) h nd u c an sub ne
  have := t.length_le
  have := (h.1 _ mem).1
  omega
end Overlap.Stars.Passage
