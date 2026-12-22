import LengthEight.Touching
open List
namespace Overlap.Stars.Cuts
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000


def bases : Bag := [[0,1,2,3,0,1,2,4],[0,1,0,3,0,1,0,4],
  [0,1,2,1,0,1,2,4],[0,1,2,3,0,1,2,1],[0,1,0,1,0,1,0,4],[0,1,0,3,0,1,0,1]]

def pool (v : W) : Bag :=
  ((windows 6 (cut v 0)).take 8).flatMap fun w =>
    if w[0]? = w[6]? then cuts (w.take 6) else []


variable {h y u : W} {a m c d x : Nat}

def Library (a m c d x : Nat) :=
  ∃ v ∈ bases, ∃ f : Nat → Nat,
    [a,m,c,d,a,m,c,x] = v.map f ∧ [a,m,c,d] = (v.take 4).map f ∧
    ∀ w ∈ windows 6 (cut [a,m,c,d,a,m,c,x] 0),
      w = vertex (w.take 6) → ∀ b ∈ cuts (w.take 6), b ∈ (pool v).map (map f)

theorem libAux {v w : W} {f : Nat → Nat}
    (e : u = w.map f) (p : w ∈ (windows 6 (cut v 0)).take 8)
    (eq : w[0]? = w[6]?) : ∀ b ∈ cuts (u.take 6), b ∈ (pool v).map (map f) := by
  rw [e,←map_take,cutMap]
  intro b k
  obtain ⟨b,h,rfl⟩ := mem_map.mp k
  exact mem_map_of_mem (mem_flatMap.mpr ⟨w,p,by rw [ite_eq_left eq];exact h⟩)

theorem library (f : d ≠ x) : Library a m c d x := by
  by_cases g : a = c
  · subst c
    by_cases u : m = d
    · subst d
      refine ⟨[0,1,0,1,0,1,0,4],by decide,code a m a m x,rfl,rfl,?_⟩
      intro w p q
      have k := places p
      simp only [mem_cons,not_mem_nil,or_false] at k
      rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact libAux (w:=[0,1,0,1,0,1,0]) rfl (by decide) (by decide)
      · have e : m = x := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
        exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
      · exact libAux (w:=[0,1,0,1,0,4,0]) rfl (by decide) (by decide)
      · exact libAux (w:=[1,0,1,0,4,0,1]) rfl (by decide) (by decide)
      · exact libAux (w:=[0,1,0,4,0,1,0]) rfl (by decide) (by decide)
      · exact libAux (w:=[1,0,4,0,1,0,1]) rfl (by decide) (by decide)
      · exact libAux (w:=[0,4,0,1,0,1,0]) rfl (by decide) (by decide)
      · have e : x = m := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
        exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
    · by_cases z : m = x
      · subst x
        refine ⟨[0,1,0,3,0,1,0,1],by decide,code a m a d m,rfl,rfl,?_⟩
        intro w p q
        have k := places p
        simp only [mem_cons,not_mem_nil,or_false] at k
        rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact libAux (w:=[0,1,0,3,0,1,0]) rfl (by decide) (by decide)
        · exact libAux (w:=[1,0,3,0,1,0,1]) rfl (by decide) (by decide)
        · exact libAux (w:=[0,3,0,1,0,1,0]) rfl (by decide) (by decide)
        · have e : d = m := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · exact libAux (w:=[0,1,0,1,0,1,0]) rfl (by decide) (by decide)
        · have e : m = d := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · exact libAux (w:=[0,1,0,1,0,3,0]) rfl (by decide) (by decide)
        · exact libAux (w:=[1,0,1,0,3,0,1]) rfl (by decide) (by decide)
      · refine ⟨[0,1,0,3,0,1,0,4],by decide,code a m a d x,rfl,rfl,?_⟩
        intro w p q
        have k := places p
        simp only [mem_cons,not_mem_nil,or_false] at k
        rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact libAux (w:=[0,1,0,3,0,1,0]) rfl (by decide) (by decide)
        · have e : m = x := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · exact libAux (w:=[0,3,0,1,0,4,0]) rfl (by decide) (by decide)
        · have e : d = m := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · exact libAux (w:=[0,1,0,4,0,1,0]) rfl (by decide) (by decide)
        · have e : m = d := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · exact libAux (w:=[0,4,0,1,0,3,0]) rfl (by decide) (by decide)
        · have e : x = m := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
  · by_cases u : m = d
    · subst d
      refine ⟨[0,1,2,1,0,1,2,4],by decide,code a m c m x,rfl,rfl,?_⟩
      intro w p q
      have k := places p
      simp only [mem_cons,not_mem_nil,or_false] at k
      rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · have e : a = c := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
        exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
      · have e : m = x := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
        exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
      · have e : c = a := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
        exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
      · exact libAux (w:=[1,0,1,2,4,0,1]) rfl (by decide) (by decide)
      · have e : a = c := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
        exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
      · exact libAux (w:=[1,2,4,0,1,2,1]) rfl (by decide) (by decide)
      · have e : c = a := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
        exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
      · have e : x = m := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
        exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
    · by_cases z : m = x
      · subst x
        refine ⟨[0,1,2,3,0,1,2,1],by decide,code a m c d m,rfl,rfl,?_⟩
        intro w p q
        have k := places p
        simp only [mem_cons,not_mem_nil,or_false] at k
        rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · have e : a = c := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · exact libAux (w:=[1,2,3,0,1,2,1]) rfl (by decide) (by decide)
        · have e : c = a := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · have e : d = m := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · have e : a = c := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · have e : m = d := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · have e : c = a := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · exact libAux (w:=[1,0,1,2,3,0,1]) rfl (by decide) (by decide)
      · refine ⟨[0,1,2,3,0,1,2,4],by decide,code a m c d x,rfl,rfl,?_⟩
        intro w p q
        have k := places p
        simp only [mem_cons,not_mem_nil,or_false] at k
        rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · have e : a = c := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · have e : m = x := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · have e : c = a := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · have e : d = m := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · have e : a = c := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · have e : m = d := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · have e : c = a := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
        · have e : x = m := Option.some.inj (congrArg (fun t => t[6]?) q.symm)
          exact False.elim (by first | exact f e | exact f e.symm | exact g e | exact g e.symm | exact u e | exact u e.symm | exact z e | exact z e.symm)
end Overlap.Stars.Cuts
