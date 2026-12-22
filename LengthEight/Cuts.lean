import LengthEight.Ends
open List
namespace Overlap.Stars.Cuts
set_option maxRecDepth 4096

def rows : List (W × W × W) := [
  ([2,1,2,3,2,1,2,4], [2,1,2,3], [2,1,2,3,2,1]),
  ([0,1,2,3,0,1,2,1], [0,1,2,3], [1,2,3,0,1,2]),
  ([2,1,2,3,2,1,2,4], [2,1,2,3], [2,3,2,1,2,4]),
  ([0,1,2,1,0,1,2,4], [0,1,2,1], [1,0,1,2,4,0]),
  ([2,1,2,3,2,1,2,4], [2,1,2,3], [2,1,2,4,2,1]),
  ([0,1,2,1,0,1,2,4], [0,1,2,1], [1,2,4,0,1,2]),
  ([2,1,2,3,2,1,2,4], [2,1,2,3], [2,4,2,1,2,3]),
  ([0,1,2,3,0,1,2,1], [0,1,2,3], [1,0,1,2,3,0])]

def cut (s : W) (i : Nat) := ((s++s++s++s).drop i).take (s.length+7)
def cuts (s : W) := (range s.length).map (cut s)

def hit (x y : W) : Nat → Nat
  | 0 => 0
  | n+1 => if x.drop (x.length-(n+1)) = y.take (n+1) ∧ n+1 ≤ x.length
            then n+1 else hit x y n

theorem hit_le {x y : W} {d : Nat} {f : Nat → Nat} (h : Bound d (x.map f) (y.map f))
    (n : Nat) : hit x y n ≤ d := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [hit]
    split
    · rename_i k
      have u := (drop_suffix (x.length-(n+1)) x).map f
      have v := (take_prefix (n+1) y).map f
      rw [←k.1] at v
      have := h _ u v
      rw [length_map,length_drop] at this
      omega
    exact ih

def bills : List (Nat × Nat × Nat × Nat) := [
  (0,0,0,2),(0,0,1,1),(0,0,2,0),(0,1,0,1),(0,1,1,0),
  (0,2,0,0),(1,0,0,1),(1,0,1,0),(1,1,0,0),(2,0,0,0)]

theorem bills_complete {l r i j : Nat} (h : l+r+i+j = 2) : (l,r,i,j) ∈ bills := by
  have split : ∀ n : Nat, n ≤ 2 → n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases split l (by omega) with rfl|rfl|rfl <;>
    rcases split r (by omega) with rfl|rfl|rfl <;>
    rcases split i (by omega) with rfl|rfl|rfl <;>
    first | omega | (have : j = 0 := (by omega);subst j;decide) |
      (have : j = 1 := (by omega);subst j;decide) | (have : j = 2 := (by omega);subst j;decide)

def check (h a b : W) (p q : Nat) (t : Nat × Nat × Nat × Nat) : Bool :=
  let x : Account := ⟨h,t.1,t.2.1⟩
  let y : Account := ⟨a,t.2.2.1,t.2.2.2⟩
  let z : Account := ⟨b,0,0⟩
  decide (p ≤ cap x y ∧ q ≤ cap y x ∧ hit h b 7 ≤ x.r ∧ hit b h 7 ≤ x.l ∧
      hit a b 7 ≤ y.r ∧ hit b a 7 ≤ y.l →
    0 < total (exposedL [1]) [x,y,z] ∧ 0 < total (exposedR [1]) [x,y,z])

def audit (row : W × W × W) : Bool :=
  (cuts row.1).all fun h => (cuts row.2.1).all fun a =>
    let p := hit h a 7
    let q := hit a h 7
    decide (2 < p+q) || (cuts row.2.2).all fun b => bills.all (check h a b p q)

set_option maxHeartbeats 4000000 in
theorem checked : rows.all audit = true := by decide +kernel

end Overlap.Stars.Cuts
