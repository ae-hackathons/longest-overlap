import LengthEight.OpenMass
open List
namespace Overlap.Stars.Exchange
variable {I L : Bag} {T : List Account} {w x : W}
set_option maxHeartbeats 600000

def high (k : Nat) := if 6 ≤ k then 24 else if 5 ≤ k then 18 else 0

def initialPrice (x : W) := (max 48 (248-13*x.length))/2
def finalPrice (x : W) := 72 - ((max 48 (247-13*x.length))/2)

def lossL (a : Account) := max (high a.l) (high a.r / 2)
def lossR (a : Account) := max (high a.r) (high a.l / 2)
def start (a : Account) := initialPrice a.word - lossL a
def finish (a : Account) := finalPrice a.word + lossR a

theorem high_le {i j : Nat} (h : i ≤ j) : high i ≤ high j := by
  unfold high
  repeat' first | omega | split

theorem le_price (a : Account) (l : 7 < a.word.length) : start a ≤ 72 ∧
    start a + lossL a = initialPrice a.word := by
  have h (n : Nat) : high n ≤ 24 := by unfold high;repeat' first | omega | split
  have := h a.l
  have := h a.r
  unfold start initialPrice lossL
  omega

theorem cover_cap {a b : Account} {k : Nat} (e : k ≤ cap a b) :
    high k ≤ lossR a + lossL b := by
  have m (v : Nat) : high v / 2 + high v / 2 = high v := by
    unfold high
    repeat' first | omega | split
  unfold cap at e
  unfold lossR lossL
  by_cases h : k ≤ a.r
  · have := high_le h;omega
  by_cases j : k ≤ b.l
  · have := high_le j;omega
  have := high_le (show k ≤ a.l by omega)
  have := high_le (show k ≤ b.r by omega)
  have := m k
  omega

theorem end_cost (n : Nat) (z : Int) (e : -2 ≤ z)
    (t : ¬ active n → z = 0) : (high n : Int) + ↑(high n / 2) ≤ 6*(n : Int) + z := by
  simp [active] at t
  unfold high
  repeat' first | omega | split

theorem price_cost (a : Account) (f : Sign) :
    (lossL a : Int) + lossR a ≤ weight f a := by
  have x : -2 ≤ fee f (selectR a) := by
    cases selectR a <;> simp [fee,price];split <;> omega
  have y : -2 ≤ -fee f (selectL a) := by
    cases selectL a <;> simp [fee,price];split <;> omega
  have r := end_cost a.r _ x (fun t => by simp [selectR,t,fee])
  have l := end_cost a.l _ y (fun t => by simp [selectL,t,fee])
  unfold lossL lossR weight Account.cost
  omega

def Adjusted (L : Bag) (extra : W → Nat) :=
  ∀ x ∈ L, first x ≠ lastV x →
  ∀ y ∈ L, first y ≠ lastV y →
  ∀ v : W, v <:+ x → v <+: y → v.length ≤ 7 →
    initialPrice y + 25*v.length ≤ 175 + finalPrice x + (if x=y then 0 else high v.length) + extra x

def OpenTest (L : Bag) := Adjusted L (fun _ => 0)

theorem compatible {extra : W → Nat} (t : Adjusted L extra) (e : T.map Account.word = L)
    (l : ∀ w ∈ L, 7 < w.length) (s : T.Pairwise Safe) : Compatible T start (fun a => finish a + extra a.word) := by
  intro a i na b j nb v su pr k
  have p : a.word ∈ L := e ▸ mem_map_of_mem i
  have q : b.word ∈ L := e ▸ mem_map_of_mem j
  have u := t _ p na _ q nb v su pr k
  have := le_price b (l _ q)
  simp only [finish]
  by_cases m : a.word = b.word
  · rw [ite_eq_left m] at u
    omega
  rw [ite_eq_right m] at u
  have := cover_cap ((safe_of_mem s i j m).1 v su pr)
  omega

theorem adequate {a : Account} (l : 7 < a.word.length) :
    175 + finish a ≤ 13*a.word.length + start a + (lossL a+lossR a) := by
  have i := le_price a l
  unfold finish finalPrice
  unfold initialPrice at i
  omega
end Overlap.Stars.Exchange
