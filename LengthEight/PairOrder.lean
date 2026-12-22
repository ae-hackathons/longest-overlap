import LengthEight.PathCuts
open List
namespace Overlap.Ordered
open Stars Stars.Passage
variable {A : List Nat} {I J : Bag} {x y : W} {a b c : Nat}

/-- A local affine upper bound sums along a path of distinct inputs. -/
theorem affine (p : I.Perm J) (nd : I.Nodup)
    (t : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → a*ov x y + b*gap x y ≤ c) :
    a*gain J + b*sumPath gap J ≤ c*(J.length-1) := by
  have h := p.nodup_iff.mp nd
  have s := p.symm.subset
  clear p
  induction J with
  | nil => simp [gain,sumPath]
  | cons x L ih =>
    cases L with
    | nil => simp [gain,sumPath]
    | cons y L =>
      specialize ih (nodup_cons.mp h).2 (fun _ m => s (mem_cons_of_mem _ m))
      have := t x (s (mem_cons_self ..)) y (s (by simp))
        (by intro e;exact (nodup_cons.mp h).1 (by simp [e]))
      simp only [gain,sumPath,length_cons,Nat.add_sub_cancel,Nat.mul_add,Nat.mul_succ] at ih ⊢
      omega

def color (x : W) := Stress.tag x / 4

theorem palette (m : x ∈ Stress.inputs A) (j : Nat) (h : j ∈ x) : color x = j/4 := by
  obtain ⟨i,_,p⟩ := mem_flatMap.mp m
  simp only [mem_cons,not_mem_nil,or_false] at p
  rcases p with rfl|rfl
  · change (4*i)/4=j/4
    simp [Stress.x] at h;omega
  change (4*i+2)/4=j/4
  simp [Stress.y] at h;omega

theorem disjoint_gap (m : x ∈ Stress.inputs A) (n : y ∈ Stress.inputs A) (e : color x ≠ color y) :
    gap x y = 104 := by
  obtain ⟨_,v,p,q,t⟩ := overlap (Stress.info _ m).1 (Stress.info _ n).1
  have z : v=[] := eq_nil_iff_forall_not_mem.mpr (by
    intro j h;exact e ((palette m j (p.subset h)).trans (palette n j (q.subset h)).symm))
  rw [gap,←t,z];rfl

theorem colors_paid (nd : A.Nodup) (p : (Stress.inputs A).Perm J) :
    104*A.length ≤ 104 + sumPath gap J := by
  have s : A ⊆ J.map color := by
    intro i m
    refine mem_map.mpr ⟨Stress.x i,p.mem_iff.mp (mem_flatMap.mpr ⟨i,m,by simp⟩),?_⟩
    change (4*i)/4=i;omega
  have d : dues (fun _ => 0) (fun _ => 104) A = 104*A.length := by
    clear s p nd
    induction A with
    | nil => rfl
    | cons i A ih => simp [dues,Nat.mul_succ] at ih ⊢;omega
  cases J with
  | nil => have := nd.length_le_of_subset s;simp only [map_nil,length_nil] at this;omega
  | cons x J =>
    have k : Cuts (x::J) color (fun _ => 0) (fun _ => 104) := by
      intro a m b n e
      rw [disjoint_gap (p.mem_iff.mpr m) (p.mem_iff.mpr n) e];exact Nat.le_refl _
    rw [←d]
    exact last_change (d:=0) (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _) k nd s

theorem pair_size (A : List Nat) : (Stress.inputs A).length=2*A.length := by
  induction A with
  | nil => rfl
  | cons i A ih => simp [Stress.inputs,Nat.mul_succ] at ih ⊢;omega

theorem paired (nd : A.Nodup) : Ready (Stress.inputs A) (Stress.inputs A) :=
  ⟨initial (fun _ m => (Stress.info _ m).1),(Stress.clean nd).maximal⟩

theorem pair_gain (nd : A.Nodup) (p : (Stress.inputs A).Perm J) : gain J ≤ 6*A.length := by
  have h := paired nd
  have v := affine (a:=104) (b:=6) (c:=624) p (Passage.distinct h) (by
    intro x m y n e
    obtain ⟨_,w,r,s,t⟩ := overlap (Stress.info _ m).1 (Stress.info _ n).1
    have := (both_of_mem h.2 _ m _ n e).1 w r s
    unfold gap;omega)
  have := colors_paid nd p
  rw [←p.length_eq,pair_size] at v
  omega

theorem pair_saves (A : List Nat) : 6*A.length ≤ gain (Stress.inputs A) := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons i A ih =>
    have k : 6 ≤ ov (Stress.x i) (Stress.y i) :=
      best_hit (z:=(Stress.x i).drop 2) (drop_suffix ..) ⟨[4*i,4*i+1],rfl⟩ (by change 6 ≤ 7; decide)
    have z : gain (Stress.inputs A) ≤ gain (Stress.y i::Stress.inputs A) := by
      cases Stress.inputs A <;> simp [gain,sumPath]
    change 6*(A.length+1) ≤ ov (Stress.x i) (Stress.y i) + gain (Stress.y i::Stress.inputs A)
    omega

theorem pair_exact (nd : A.Nodup) :
    Best (Stress.inputs A) (Stress.inputs A) ∧ (∀ J, Best (Stress.inputs A) J → gain J = 6*A.length) ∧
    ∃ opt, Minimum (Stress.inputs A) opt ∧ opt.length = 10*A.length := by
  have h : Best (Stress.inputs A) (Stress.inputs A) :=
    ⟨.refl _,fun _ p => Nat.le_trans (pair_gain nd p) (pair_saves _)⟩
  have e (J) (p : Best (Stress.inputs A) J) : gain J = 6*A.length :=
    Nat.le_antisymm (pair_gain nd p.1) (Nat.le_trans (pair_saves _) (p.2 _ (.refl _)))
  obtain ⟨w,m,t⟩ := realize_best (Passage.distinct (paired nd)) (fun _ i => (Stress.info _ i).1) h
  rw [pair_size,e _ h] at t
  exact ⟨h,e,w,m,by omega⟩
end Overlap.Ordered
