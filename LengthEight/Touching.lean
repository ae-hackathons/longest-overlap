import LengthEight.Junction
open List
namespace Overlap.Stars
open Cuts

variable {m : Nat} {T U : List Account}

def Estimate (m : Nat) (T : List Account) :=
  Paid T (6*total (exposedL [m]) T) ∧ Paid T (6*total (exposedR [m]) T)

theorem Estimate.append (p : Estimate m T) (q : Estimate m U) : Estimate m (T++U) := by
  have x := p.1.append q.1
  have y := p.2.append q.2
  simpa only [Estimate,total,map_append,sum_append,Nat.left_distrib] using And.intro x y

theorem Estimate.perm (p : Estimate m T) (e : T.Perm U) : Estimate m U := by
  unfold Estimate
  rw [←total_perm _ e,←total_perm _ e]
  exact ⟨p.1.perm e,p.2.perm e⟩

theorem Estimate.paid (p : Estimate m T) (lim : Limited T) : Paid T 6 := by
  specialize lim [m]
  unfold Estimate Paid at p
  unfold Paid
  omega

end Overlap.Stars
