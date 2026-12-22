import LengthEight.Network
open List
namespace Overlap.Stars.Five
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def H : W := [1,0,0,0,2,0,0,0,1,0,0,0,2,0,0]
def A : W := [0,0,1,0,0,0,1,0,0,0,1]
def B : W := [0,0,0,0,2,0,0,0,0,2,0,0]
def U : W := [0,0,0,1,0,0,0,1,0,0,0,2,0,0,0,0,2,0,0,0,1,0,0,0]
def G : W := [1,0,0,0,2,0,0,0,1,0,0,0,2,0,0,1,0,0,0,1,0,0,0,1,0,0,0,0,2,0,0,0,0,2,0,0]
def I : Bag := [H,A,B].flatMap (windows 7)

theorem four : Meets H A := by
  exact ⟨⟨[1,0,0,0,2,0,0],rfl,⟨[0,1,0,0,0,2,0,0],rfl⟩,⟨[1,0,0,0,2,0,0,0],rfl⟩⟩,
    ⟨[0,0,1,0,0,0,1],rfl,⟨[0,0,0,1],rfl⟩,⟨[0,0,1,0],rfl⟩⟩,
    [0,0,0,1,0,0,0],rfl,⟨[1,0,0,0,2],[2,0,0],rfl⟩,⟨[0,0,1],[1],rfl⟩⟩

theorem five : Meets H B := by
  exact ⟨⟨[1,0,0,0,2,0,0],rfl,⟨[0,1,0,0,0,2,0,0],rfl⟩,⟨[1,0,0,0,2,0,0,0],rfl⟩⟩,
    ⟨[0,0,0,0,2,0,0],rfl,⟨[0,0,2,0,0],rfl⟩,⟨[0,0,0,0,2],rfl⟩⟩,
    [0,0,0,2,0,0,0],rfl,⟨[1],[1,0,0,0,2,0,0],rfl⟩,⟨[0],[0,2,0,0],rfl⟩⟩

theorem residual : Run [H,A,B] [G] := by
  have f : MaxAt 2 [H,A,B] := by
    simp [MaxAt,Both]
    repeat' first | constructor | apply ExampleStar.bound | decide +kernel
  have j : MaxAt 0 [[1,0,0,0,2,0,0,0,1,0,0,0,2,0,0,1,0,0,0,1,0,0,0,1],B] := by
    simp [MaxAt,Both]
    exact ⟨ExampleStar.bound (by decide +kernel),ExampleStar.bound (by decide +kernel)⟩
  exact .trans (.join [1,0,0,0,2,0,0,0,1,0,0,0,2] [0,0] [1,0,0,0,1,0,0,0,1] [B] f)
    (.join [1,0,0,0,2,0,0,0,1,0,0,0,2,0,0,1,0,0,0,1,0,0,0,1] [] B [] j)

theorem obstruction :
    Cuts.Pair4 H A ∧ B.length = 12 ∧ Meets H B ∧ I.Nodup ∧ Ready I [H,A,B] ∧
    Run [H,A,B] [G] ∧ Run I [G] ∧ Covers I U ∧ (∀ v, Covers I v → 24 ≤ v.length) ∧
    U.length = 24 ∧ I.length = 17 ∧ G.length = 36 ∧
    25*I.length + 6 < 12*G.length ∧ 12*G.length + 168 = 25*U.length := by
  have nd : I.Nodup := by unfold I;decide +kernel
  have d : Decomp I [H,A,B] := ⟨by simp [H,A,B],Perm.refl _⟩
  refine ⟨⟨rfl,rfl,four⟩,rfl,five,nd,⟨d,?_⟩,residual,reassemble nd d residual,?_,?_,
    rfl,rfl,rfl,by decide,rfl⟩
  · simp [MaxAt,Both]
    repeat' first | constructor | apply ExampleStar.bound | decide +kernel
  · have m : I.all (fun w => decide (w ∈ windows 7 U)) = true := by decide +kernel
    intro w e
    exact (win_iff.mp (of_decide_eq_true (all_eq_true.mp m w e))).2
  intro v c
  have z := shortfall d nd c
  change 38 ≤ v.length - 7 + 7*3 at z
  omega
end Overlap.Stars.Five
