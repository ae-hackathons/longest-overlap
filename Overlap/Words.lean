import Overlap.Rule
open List
namespace Overlap

-- k = K+1, m = d+1, t is arbitrary padding. Every letter is at most i+3.
def K (d t : Nat) := 4*d+7+t
def N (d t : Nat) := 6*d+12+2*t
def D (d : Nat) : W := replicate d 0
def J (d : Nat) : W := 0 :: D d
def A (d : Nat) : W := 1 :: J d
def R (d : Nat) : W := A d ++ J d
def Z (t : Nat) : W := replicate t 1
def tag (i : Nat) := i+3
def H (d t : Nat) := Z t ++ R d ++ [2] ++ R d
def Q (d t i : Nat) := tag i :: (Z t ++ R d)
def P (d t i : Nat) := tag i :: H d t
def Left (d t i : Nat) := D d ++ P d t i ++ Q d t i ++ [2] ++ A d
def Right (d t i : Nat) := J d ++ J d ++ Q d t i ++ Q d t i ++ [tag i]
def Tail (d t i : Nat) := J d ++ Q d t i ++ Q d t i ++ [tag i]
def Bad (d t i : Nat) := Left d t i ++ Tail d t i
def Good (d t i : Nat) := Q d t i ++ P d t i
def Pieces (d t i : Nat) := [Left d t i,Right d t i]

variable {d t i j : Nat}

@[simp] theorem lenD (d : Nat) : (D d).length = d := by simp [D]
@[simp] theorem lenJ (d : Nat) : (J d).length = d+1 := by simp [J]
@[simp] theorem lenA (d : Nat) : (A d).length = d+2 := by simp [A]
@[simp] theorem lenR (d : Nat) : (R d).length = 2*d+3 := by simp [R] <;> omega
@[simp] theorem lenZ (t : Nat) : (Z t).length = t := by simp [Z]
@[simp] theorem lenH (d t : Nat) : (H d t).length = K d t := by simp [H,K] <;> omega
@[simp] theorem lenQ (d t i : Nat) : (Q d t i).length = 2*d+4+t := by simp [Q] <;> omega
@[simp] theorem lenP (d t i : Nat) : (P d t i).length = K d t+1 := by simp [P]
@[simp] theorem lenGood (d t i : Nat) : (Good d t i).length = N d t := by simp [Good,N,K] <;> omega
@[simp] theorem lenLeft (d t i : Nat) : (Left d t i).length = K d t + (K d t+1) := by
  simp [Left,K] <;> omega
@[simp] theorem lenRight (d t i : Nat) : (Right d t i).length = K d t + (2*d+4+t) := by
  simp [Right,K] <;> omega
@[simp] theorem lenBad (d t i : Nat) : (Bad d t i).length = 2*N d t + (d+1) := by
  simp [Bad,Tail,N,K] <;> omega

theorem right_eq : Right d t i = J d ++ Tail d t i := by simp [Right,Tail]
theorem left_eq : Left d t i = (D d ++ P d t i ++ Q d t i ++ [2,1]) ++ J d := by
  simp [Left,A]

@[simp] theorem tagH : tag j ∉ H d t := by simp [H,Z,R,A,J,D,tag] <;> omega
@[simp] theorem tagQ : tag j ∈ Q d t i ↔ j = i := by simp [Q,Z,R,A,J,D,tag] <;> omega
@[simp] theorem tagP : tag j ∈ P d t i ↔ j = i := by simp [P,tagH,show (tag j = tag i) = (j=i) by unfold tag;simp]
@[simp] theorem tagLeft : tag j ∈ Left d t i ↔ j = i := by
  simp [Left,D,A,J,tag,P,H,Q,R,Z] <;> omega
@[simp] theorem tagRight : tag j ∈ Right d t i ↔ j = i := by
  simp [Right,D,J,tag,Q,R,A,Z] <;> omega
@[simp] theorem tagBad : tag j ∈ Bad d t i ↔ j = i := by
  simp [Bad,Tail,Left,D,A,J,tag,P,H,Q,R,Z] <;> omega
@[simp] theorem noTwo : 2 ∉ Right d t i := by simp [Right,J,D,Q,Z,A,R,tag] <;> omega
end Overlap
