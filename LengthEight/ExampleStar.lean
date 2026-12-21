import LengthEight.Host
open List
namespace Overlap.Stars.ExampleStar
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def H : W := [2,1,0,1,3,1,0,1,2,1,0,1,3,1,0]
def A : W := [0,1,2,1,0,1,2,1,0,1,2]
def B : W := [2,1,0,1,3,1,2,1,0,1,3,1,2]
def U : W := [1,0,1,2,1,0,1,2,1,0,1,3,1,2,1,0,1,3,1,0,1,2,1,0,1]
def G : W := [0,1,2,1,0,1,2,1,0,1,2,1,0,1,3,1,0,1,2,1,0,1,3,1,0,2,1,0,1,3,1,2,1,0,1,3,1,2]
def I : Bag := [H,A,B].flatMap (windows 7)

theorem example_star : Star H [A,B] := by
  have h : ClosedAt 7 H := ⟨[2,1,0,1,3,1,0], rfl, ⟨[1,2,1,0,1,3,1,0], rfl⟩, ⟨[2,1,0,1,3,1,0,1], rfl⟩⟩
  refine ⟨by decide, ?_⟩
  intro x m
  simp only [mem_cons,not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact ⟨by decide,by decide,⟨[0,1,2,1,0,1,2], rfl, ⟨[1,0,1,2], rfl⟩, ⟨[0,1,2,1], rfl⟩⟩,h,⟨[1,0,1,2,1,0,1], rfl, ⟨[0,1,2], [2], rfl⟩, ⟨[2,1,0,1,3], [3,1,0], rfl⟩⟩⟩
  · exact ⟨by decide,by decide,⟨[2,1,0,1,3,1,2], rfl, ⟨[1,0,1,3,1,2], rfl⟩, ⟨[2,1,0,1,3,1], rfl⟩⟩,h,⟨[1,2,1,0,1,3,1], rfl, ⟨[2,1,0,1,3], [2], rfl⟩, ⟨[2,1,0,1,3,1,0], [0], rfl⟩⟩⟩

def test (x y : W) (d : Nat) :=
  (range (x.length+1)).all fun i => decide (x.drop (x.length-i) = y.take i → i ≤ d)

theorem bound {x y : W} {d : Nat} (h : test x y d = true) : Bound d x y := by
  intro v a b
  have u := a.length_le
  exact of_decide_eq_true (all_eq_true.mp h v.length (mem_range.mpr (by omega)))
    ((suffix_iff_eq_drop.mp a).symm.trans (prefix_iff_eq_take.mp b))

theorem residual : Run [H,A,B] [G] := by
  have f : MaxAt 1 [A,H,B] := by
    simp [MaxAt,Both]
    repeat' first | constructor | apply bound | decide +kernel
  have j : MaxAt 0 [[0,1,2,1,0,1,2,1,0,1,2,1,0,1,3,1,0,1,2,1,0,1,3,1,0],B] := by
    simp [MaxAt,Both]
    exact ⟨bound (by decide +kernel),bound (by decide +kernel)⟩
  exact .trans (.reorder (Perm.swap _ _ _)) (.trans
    (.join [0,1,2,1,0,1,2,1,0,1] [2] [1,0,1,3,1,0,1,2,1,0,1,3,1,0] [B] f)
    (.join [0,1,2,1,0,1,2,1,0,1,2,1,0,1,3,1,0,1,2,1,0,1,3,1,0] [] B [] j))

theorem clean : I.Nodup := by unfold I; decide +kernel
theorem decomp : Decomp I [H,A,B] := by
  refine ⟨?_,Perm.refl _⟩
  simp [H,A,B]

theorem local_obstruction :
    Star H [A,B] ∧ Clean 7 [H,A,B] ∧ Run [H,A,B] [G] ∧ Run I [G] ∧
    Covers I U ∧ (∀ v, Covers I v → 25 ≤ v.length) ∧
    U.length = 25 ∧ I.length = 18 ∧ G.length = 38 ∧
    25*I.length < 12*G.length ∧ 12*G.length < 25*U.length := by
  refine ⟨example_star,clean,residual,reassemble clean decomp residual,?_,?_,
    rfl,rfl,rfl,by decide,by decide⟩
  · have m : I.all (fun w => decide (w ∈ windows 7 U)) = true := by decide +kernel
    intro w e
    exact (win_iff.mp (of_decide_eq_true (all_eq_true.mp m w e))).2
  intro v c
  have z := shortfall decomp clean c
  change 39 ≤ v.length - 7 + 7*3 at z
  omega
end Overlap.Stars.ExampleStar
