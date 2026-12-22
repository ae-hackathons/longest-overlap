import LengthEight.Mixture
open List
namespace Overlap.Stars.Double
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
def I : W := [2,1,0,1,3,1,0,1,2,1,0,1,3,1,0]
def J : W := [0,1,2,1,0,1,2,1,0,1,2]
def K : W := [2,1,0,1,3,1,2,1,0,1,3,1,2]
def X : W := [4,1,0,1,3,1,0,1,4,1,0,1,3,1,0]
def Y : W := [0,1,4,1,0,1,4,1,0,1,4]
def M : W := [0,1,2,1,0,1,2,1,0,1,2,1,0,1,3,1,0,1,2,1,0,1,3,1,0]
def N : W := [4,1,0,1,3,1,0,1,4,1,0,1,3,1,0,1,4,1,0,1,4,1,0,1,4]
def G : W := [4,1,0,1,3,1,0,1,4,1,0,1,3,1,0,1,4,1,0,1,4,1,0,1,4,0,1,2,1,0,1,2,1,0,1,2,1,0,1,3,1,0,1,2,1,0,1,3,1,0,2,1,0,1,3,1,2,1,0,1,3,1,2]
def U : W := [2,1,0,1,3,1,0,1,4,1,0,1,4,1,0,1,3,1,0,1,2,1,0,1,2,1,0,1,3,1,2,1,0,1,3,1,0]
def L : Bag := [I,J,K,X,Y]
def inputs := L.flatMap (windows 7)

theorem ij : Meets I J := by
  exact ⟨⟨[2,1,0,1,3,1,0],rfl,⟨[1,2,1,0,1,3,1,0],rfl⟩,⟨[2,1,0,1,3,1,0,1],rfl⟩⟩,
    ⟨[0,1,2,1,0,1,2],rfl,⟨[1,0,1,2],rfl⟩,⟨[0,1,2,1],rfl⟩⟩,
    [1,0,1,2,1,0,1],rfl,⟨[2,1,0,1,3],[3,1,0],rfl⟩,⟨[0,1,2],[2],rfl⟩⟩

theorem ik : Meets I K := by
  exact ⟨⟨[2,1,0,1,3,1,0],rfl,⟨[1,2,1,0,1,3,1,0],rfl⟩,⟨[2,1,0,1,3,1,0,1],rfl⟩⟩,
    ⟨[2,1,0,1,3,1,2],rfl,⟨[1,0,1,3,1,2],rfl⟩,⟨[2,1,0,1,3,1],rfl⟩⟩,
    [1,2,1,0,1,3,1],rfl,⟨[2,1,0,1,3,1,0],[0],rfl⟩,⟨[2,1,0,1,3],[2],rfl⟩⟩

theorem xy : Meets X Y := by
  exact ⟨⟨[4,1,0,1,3,1,0],rfl,⟨[1,4,1,0,1,3,1,0],rfl⟩,⟨[4,1,0,1,3,1,0,1],rfl⟩⟩,
    ⟨[0,1,4,1,0,1,4],rfl,⟨[1,0,1,4],rfl⟩,⟨[0,1,4,1],rfl⟩⟩,
    [1,0,1,4,1,0,1],rfl,⟨[4,1,0,1,3],[3,1,0],rfl⟩,⟨[0,1,4],[4],rfl⟩⟩

theorem ix : Meets I X := by
  exact ⟨⟨[2,1,0,1,3,1,0],rfl,⟨[1,2,1,0,1,3,1,0],rfl⟩,⟨[2,1,0,1,3,1,0,1],rfl⟩⟩,
    ⟨[4,1,0,1,3,1,0],rfl,⟨[1,4,1,0,1,3,1,0],rfl⟩,⟨[4,1,0,1,3,1,0,1],rfl⟩⟩,
    [1,0,1,3,1,0,1],rfl,⟨[2],[2,1,0,1,3,1,0],rfl⟩,⟨[4],[4,1,0,1,3,1,0],rfl⟩⟩

theorem shape : Cluster L [I,X] := by
  have a : Cluster [I,J,K] [I] := by
    refine .single ⟨rfl,rfl,ij⟩ ?_
    intro b e
    obtain rfl := mem_singleton.mp e
    exact ⟨rfl,ik⟩
  have b : Cluster [X,Y] [X] := .single ⟨rfl,rfl,xy⟩ (by simp)
  exact .glue a b (mem_cons_self ..) (mem_cons_self ..) ix

theorem run : Run L [G] := by
  have f : MaxAt 1 [J,I,K,X,Y] := by
    simp [MaxAt,Both]
    repeat' first | constructor | apply ExampleStar.bound | decide +kernel
  have g : MaxAt 1 [X,Y,M,K] := by
    simp [MaxAt,Both]
    repeat' first | constructor | apply ExampleStar.bound | decide +kernel
  have j : MaxAt 0 [N,M,K] := by
    simp [MaxAt,Both]
    repeat' first | constructor | apply ExampleStar.bound | decide +kernel
  have t : MaxAt 0 [N++M,K] := by
    simp [MaxAt,Both]
    repeat' first | constructor | apply ExampleStar.bound | decide +kernel
  have p : [M,K,X,Y].Perm [X,Y,M,K] := perm_append_comm (l₁:=[M,K]) (l₂:=[X,Y])
  exact .trans (.reorder (Perm.swap J I [K,X,Y])) (.trans
    (.join [0,1,2,1,0,1,2,1,0,1] [2] [1,0,1,3,1,0,1,2,1,0,1,3,1,0] [K,X,Y] f)
    (.trans (.reorder p) (.trans (.join [4,1,0,1,3,1,0,1,4,1,0,1,3,1] [0] [1,4,1,0,1,4,1,0,1,4] [M,K] g)
    (.trans (.join N [] M [K] j) (.join (N++M) [] K [] t)))))

theorem two_host_sharp :
    Cluster L [I,X] ∧ inputs.Nodup ∧ Decomp inputs L ∧ Run L [G] ∧ Run inputs [G] ∧
    Covers inputs U ∧ (∀ v, Covers inputs v → 37 ≤ v.length) ∧
    U.length = 37 ∧ inputs.length = 30 ∧ G.length = 63 ∧
    12*G.length = 25*inputs.length + 6 ∧ 12*G.length + 169 = 25*U.length ∧
    (∀ g, Run L [g] → g.length ≤ 63) := by
  have nd : inputs.Nodup := by unfold inputs L;decide +kernel
  have d : Decomp inputs L := ⟨by simp [L,I,J,K,X,Y],Perm.refl _⟩
  refine ⟨shape,nd,d,run,reassemble nd d run,?_,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · have m : inputs.all (fun w => decide (w ∈ windows 7 U)) = true := by decide +kernel
    intro w e
    exact (win_iff.mp (of_decide_eq_true (all_eq_true.mp m w e))).2
  · intro v c
    have z := shortfall d nd c
    change 65 ≤ v.length - 7 + 7*5 at z
    omega
  intro g r
  have k := cluster_six shape d nd r
  change 12*g.length ≤ 25*30 + 6 at k
  omega
end Overlap.Stars.Double
