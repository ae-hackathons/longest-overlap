import LengthEight.Obstruction
open List
namespace Overlap

/- The two inequalities in SourceBounds are INTERFACES to external
   theorems. This file does not formalize the extraction of culprits
   or the Lyndon-word counting theorem. -/
structure CycleData where
  weight : Nat
  closing : Nat
def CycleData.charge (c : CycleData) := c.closing + 2 - c.weight
def CycleData.shorter (k : Nat) (c : CycleData) := 1 ≤ c.weight ∧ c.closing < k
def SourceBounds (k n g : Nat) (C : List CycleData) :=
  (∀ c ∈ C, c.shorter k) ∧
  g + (C.map CycleData.weight).sum ≤ 2*n + (C.map CycleData.closing).sum ∧
  (C.map CycleData.charge).sum ≤ n

theorem bounded_charge (k : Nat) (hk : 2 ≤ k) (C : List CycleData)
    (u : ∀ c ∈ C, c.shorter k) :
    k*(C.map CycleData.closing).sum ≤ k*(C.map CycleData.weight).sum +
      (k-2)*(C.map CycleData.charge).sum := by
  induction C with
  | nil => simp
  | cons c C ih =>
    have v := ih (fun _ m => u _ (mem_cons_of_mem _ m))
    obtain ⟨w,l⟩ := u _ (mem_cons_self ..)
    have z : k*c.closing ≤ k*c.weight + (k-2)*c.charge := by
      have h : c.charge ≤ k := by unfold CycleData.charge;omega
      have t := Nat.mul_le_mul_left k (show c.closing + 2 ≤ c.weight + c.charge by
        unfold CycleData.charge;omega)
      rw [Nat.mul_add,Nat.mul_add] at t
      have e := Nat.add_mul (k-2) 2 c.charge
      rw [Nat.sub_add_cancel hk] at e
      omega
    simp only [map_cons,sum_cons,Nat.mul_add]
    omega

theorem comparison {k n g : Nat} {C : List CycleData} (hk : 2 ≤ k)
    (s : SourceBounds k n g C) : k*g ≤ (3*k-2)*n := by
  obtain ⟨u,b,t⟩ := s
  have y := bounded_charge k hk C u
  have z := Nat.mul_le_mul_left (k-2) t
  have w := Nat.mul_le_mul_left k b
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm k 2] at w
  rw [show 3*k-2=2*k+(k-2) by omega,Nat.add_mul,Nat.mul_assoc]
  omega

theorem eleven_fourths {n g : Nat} {C : List CycleData}
    (s : SourceBounds 8 n g C) : 4*g ≤ 11*n := by
  have := comparison (by decide) s
  omega
end Overlap
