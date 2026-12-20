import Overlap.Windows
open List
namespace Overlap

def Bound (d : Nat) (a b : W) := ∀ v : W, v <:+ a → v <+: b → v.length ≤ d
def Both (d : Nat) (a b : W) := Bound d a b ∧ Bound d b a
def MaxAt (d : Nat) (L : Bag) := L.Pairwise (Both d)

/-- Lists represent multisets. Reordering is free. A merge must use
an overlap as long as every overlap between distinct live positions. -/
inductive Run : Bag → Bag → Prop where
  | reorder {L R : Bag} (p : L.Perm R) : Run L R
  | join (x v y : W) (L : Bag) (h : MaxAt v.length ((x++v)::(v++y)::L)) :
      Run ((x++v)::(v++y)::L) ((x++v++y)::L)
  | trans {L M R : Bag} : Run L M → Run M R → Run L R

variable {K : Nat} {w a b : W} {L R : Bag}

theorem disjoint_bound (h : ∀ x ∈ windows K a, x ∉ windows K b) : Bound K a b := by
  intro v ha hb
  apply Nat.le_of_not_gt
  intro l
  have q : (v.take (K+1)).length = K+1 := by simp;omega
  have g := (List.take_prefix (K+1) v).isInfix
  exact h _ (win_iff.mpr ⟨q,g.trans ha.isInfix⟩) (win_iff.mpr ⟨q,g.trans hb.isInfix⟩)

def Clean (K : Nat) (L : Bag) := (L.flatMap (windows K)).Nodup

theorem Clean.maximal (h : Clean K L) : MaxAt K L := by
  unfold Clean at h
  unfold MaxAt
  induction L with
  | nil => simp
  | cons u t ih =>
    rw [flatMap_cons,nodup_append] at h
    refine pairwise_cons.mpr ⟨?_,ih h.2.1⟩
    intro w hw
    have no : ∀ x ∈ windows K u, x ∉ windows K w :=
      fun x hx m => h.2.2 x hx x (mem_flatMap.mpr ⟨w,hw,m⟩) rfl
    exact ⟨disjoint_bound no,disjoint_bound (fun x m p => no x p m)⟩

theorem phase_single (h : K < w.length) (clean : Clean K (w::L)) :
    Run (windows K w ++ L) (w::L) := by
  induction w generalizing L with
  | nil => simp at h
  | cons a v ih =>
    simp only [length_cons] at h
    rw [front a (by omega : K ≤ v.length),cons_append]
    by_cases hv : K = v.length
    · rw [short (K:=K) (by omega : v.length ≤ K),hv,take_length,nil_append]
      exact .reorder (Perm.refl _)
    have cl : Clean K ((a::v.take K)::v::L) := by
      unfold Clean at *
      have q : windows K (a::v.take K) = [a::v.take K] := by
        have l : (v.take K).length = K := by simp;omega
        rw [front a (K:=K) (by omega : K ≤ (v.take K).length),short (K:=K) (by omega : (v.take K).length ≤ K),take_take,Nat.min_self]
      rw [flatMap_cons,front a (by omega : K ≤ v.length)] at clean
      simpa only [flatMap_cons,q,singleton_append,cons_append,nil_append] using clean
    have cr : Clean K (v::(a::v.take K)::L) :=
      ((Perm.swap _ _ _).flatMap_right (windows K)).nodup_iff.mp cl
    have f := ih (by omega) cr
    have g := Run.join [a] (v.take K) (v.drop K) L
    simp only [nil_append,take_append_drop,cons_append,show (v.take K).length = K by simp;omega] at g
    exact .trans (.reorder perm_middle.symm) (.trans f (.trans (.reorder (Perm.swap _ _ _)) (g cl.maximal)))

theorem phase_all (h : ∀ w ∈ R, K < w.length) (clean : Clean K (R++L)) :
    Run (R.flatMap (windows K) ++ L) (R++L) := by
  induction R generalizing L with
  | nil => exact .reorder (Perm.refl _)
  | cons w r ih =>
    rw [cons_append] at clean ⊢
    rw [flatMap_cons,append_assoc]
    have cl : Clean K (r++w::L) :=
      (perm_middle.symm.flatMap_right (windows K)).nodup_iff.mp clean
    have t := ih (L:=windows K w ++ L) (fun a ha => h a (mem_cons_of_mem _ ha))
    have eq : (windows K w).flatMap (windows K) = windows K w := by
      suffices ∀ P : Bag, (∀ x ∈ P, x.length = K+1) → P.flatMap (windows K) = P from
        this _ (fun x hx => (win_iff.mp hx).1)
      intro P
      induction P with
      | nil => simp
      | cons x xs ih =>
        intro all
        have m : x.length = K+1 := all _ (mem_cons_self ..)
        have q : windows K x = [x] := by
          unfold windows
          rw [show x.length-K=1 by omega]
          simp [List.range_succ,←m]
        rw [flatMap_cons,q,ih (fun y hy => all y (mem_cons_of_mem _ hy)),singleton_append]
    have aux : Clean K (r ++ (windows K w ++ L)) := by
      unfold Clean at *
      simpa only [flatMap_append,flatMap_cons,eq] using cl
    have p : (windows K w ++ (r.flatMap (windows K) ++ L)).Perm
        (r.flatMap (windows K) ++ (windows K w ++ L)) := by
      rw [← append_assoc,← append_assoc]
      exact perm_append_comm.append_right _
    have q : (r ++ (windows K w ++ L)).Perm (windows K w ++ (r ++ L)) := by
      rw [← append_assoc,← append_assoc]
      exact perm_append_comm.append_right _
    exact .trans (.reorder p) (.trans (t aux) (.trans (.reorder q) (phase_single (h w (mem_cons_self ..)) clean)))
end Overlap
