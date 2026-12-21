import LengthEight.Balance
open List
namespace Overlap
namespace Eight

def pool (i : Nat) : Bag := [[tag i,1,0,0,2,1,0,0],
  [1,0,0,2,1,0,0,tag i],
  [0,0,2,1,0,0,tag i,1],
  [0,2,1,0,0,tag i,1,0],
  [2,1,0,0,tag i,1,0,0],
  [1,0,0,tag i,1,0,0,2],
  [0,0,tag i,1,0,0,2,1],
  [0,tag i,1,0,0,2,1,0],
  [0,0,tag i,1,0,0,tag i,1],
  [0,tag i,1,0,0,tag i,1,0],
  [tag i,1,0,0,tag i,1,0,0],
  [1,0,0,tag i,1,0,0,tag i]]

theorem split_pool (i : Nat) : pool i = (Pieces 0 0 i).flatMap (windows 7) := by rfl

def Allowed (w : W) := ∃ i, w ∈ pool i

def pick : W → Nat
  | [] => 0
  | (i+3):: _ => i
  | _::xs => pick xs

def tokens : W → Nat
  | [] => 0
  | (_+3)::xs => tokens xs + 1
  | _::xs => tokens xs

def rate (z : Nat → Nat) (w : W) :=
  if tokens w = 2 then 72 + 6*z (pick w) else 42 - 3*z (pick w)
def bill (z : Nat → Nat) (L : Bag) := (L.map (rate z)).sum
def score (z : Nat → Nat) (w : W) := bill z (windows 7 w)
def vertex (i : Nat) : W := [1,0,0,tag i,1,0,0]
def phase (w : W) (j : Nat) := ((w.drop j).take 4).map (fun a => min a 2)

variable {x w : W} {L : Bag} {i : Nat}
theorem unpack {P : W → Prop} (m : w ∈ pool i)
    (h0 : P [tag i,1,0,0,2,1,0,0])
    (h1 : P [1,0,0,2,1,0,0,tag i])
    (h2 : P [0,0,2,1,0,0,tag i,1])
    (h3 : P [0,2,1,0,0,tag i,1,0])
    (h4 : P [2,1,0,0,tag i,1,0,0])
    (h5 : P [1,0,0,tag i,1,0,0,2])
    (h6 : P [0,0,tag i,1,0,0,2,1])
    (h7 : P [0,tag i,1,0,0,2,1,0])
    (h8 : P [0,0,tag i,1,0,0,tag i,1])
    (h9 : P [0,tag i,1,0,0,tag i,1,0])
    (h10 : P [tag i,1,0,0,tag i,1,0,0])
    (h11 : P [1,0,0,tag i,1,0,0,tag i]) : P w := by
  simp only [pool,mem_cons,not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem phases (h : Allowed w) :
    phase w 0 = phase w 4 ∧ phase w 0 ≠ phase w 1 ∧
    phase w 0 ≠ phase w 2 ∧ phase w 0 ≠ phase w 3 := by
  obtain ⟨i,m⟩ := h
  refine unpack (P:=fun w => phase w 0 = phase w 4 ∧ phase w 0 ≠ phase w 1 ∧
    phase w 0 ≠ phase w 2 ∧ phase w 0 ≠ phase w 3) m ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [phase,tag,take_succ_cons,drop_succ_cons,show min (i+3) 2 = 2 by omega]

theorem phase_window (j k : Nat) (h : k ≤ 4) :
    phase ((w.drop j).take 8) k = phase w (j+k) := by
  unfold phase
  rw [drop_take,take_take,Nat.min_eq_left (by omega),drop_drop]

theorem phase4 (h : ∀ a ∈ windows 7 w, Allowed a) (j : Nat) (hj : j+8 ≤ w.length) :
    phase w j = phase w (j+4) := by
  have m : (w.drop j).take 8 ∈ windows 7 w :=
    win_iff.mpr ⟨by simp;omega,(take_prefix ..).isInfix.trans (drop_suffix ..).isInfix⟩
  have q := (phases (h _ m)).1
  rw [phase_window _ _ (by decide),phase_window _ _ (by decide)] at q
  exact q

theorem sizes (cl : ClosedAt 7 w) (l : 7 < w.length)
    (h : ∀ a ∈ windows 7 w, Allowed a) :
    w.length = 11 ∨ w.length = 15 ∨ 17 ≤ w.length := by
  obtain ⟨z,r,p,s⟩ := cl
  rw [prefix_iff_eq_take,r] at p
  rw [suffix_iff_eq_drop,r] at s
  have e : phase w 0 = phase w (w.length-7) := by
    have f := congrArg (fun v : W => (v.take 4).map (fun a => min a 2)) (p.symm.trans s)
    simpa [phase,take_take] using f
  have m : (w.drop 0).take 8 ∈ windows 7 w :=
    win_iff.mpr ⟨by simp;omega,(take_prefix ..).isInfix.trans (drop_suffix ..).isInfix⟩
  have b := (phases (h _ m)).2
  rw [phase_window _ _ (by decide),phase_window _ _ (by decide),
    phase_window _ _ (by decide),phase_window _ _ (by decide)] at b
  simp only [Nat.zero_add] at b
  have neq : ∀ j : Nat, j+7 ≤ w.length → j ≤ 9 →
      phase w 0 = phase w j → j = 0 ∨ j = 4 ∨ j = 8 := by
    intro j a c d
    have f : ∀ i, i ≤ j → 4 ≤ i → phase w i = phase w (i-4) := by
      intro i hi hi'
      have t := phase4 h (i-4) (by omega)
      rw [Nat.sub_add_cancel hi'] at t
      exact t.symm
    have small : ∀ i : Nat, i < 4 → phase w 0 = phase w i → i = 0 := by
      intro i hi g
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl
      · rfl
      · exact (b.1 g).elim
      · exact (b.2.1 g).elim
      exact (b.2.2 g).elim
    by_cases t : j < 4
    · exact .inl (small j t d)
    have q := d.trans (f j (by omega) (by omega))
    by_cases u : j < 8
    · have := small _ (by omega : j-4 < 4) q
      omega
    have := small _ (by omega : j-4-4 < 4) (q.trans (f (j-4) (by omega) (by omega)))
    omega
  by_cases u : 17 ≤ w.length
  · exact .inr (.inr u)
  have := neq _ (by omega : w.length-7+7 ≤ w.length) (by omega) e
  omega
end Eight
end Overlap
