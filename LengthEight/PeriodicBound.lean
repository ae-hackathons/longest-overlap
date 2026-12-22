import LengthEight.ShortBorders
open List
namespace Overlap.Ordered
open Stars Stars.Passage
variable {I L M : Bag} {x g opt : W} {p : Nat}
set_option maxHeartbeats 1000000

def weight : Nat → Nat
  | 1 => 71
  | 2 => 46
  | 3 => 22
  | 4 => 10
  | 5 => 4
  | 6 => 1
  | _ => 0

def penalty (x : W) :=
  if Period 1 x then 71 else if Period 2 x then 46 else if Period 3 x then 22 else
  if Period 4 x then 10 else if Period 5 x then 4 else if Period 6 x then 1 else 0

theorem weight_le (h : Period p x) : weight p ≤ penalty x := by
  by_cases e : p ≤ 6
  · rcases (show p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [weight,penalty,h] <;> grind
  have : weight p=0 := by unfold weight;split <;> omega
  rw [this];omega

theorem charged_period (h : Period p x) :
    weight p * (x.length-7) ≤ pay penalty (windows 7 x) := by
  have q : ∀ A : Bag, A ⊆ windows 7 x → weight p * A.length ≤ pay penalty A := by
    intro A
    induction A with
    | nil => simp
    | cons a A ih =>
      intro s
      have := weight_le (on_infix h (win_iff.mp (s (mem_cons_self ..))).2)
      specialize ih (fun _ i => s (mem_cons_of_mem _ i))
      simp only [pay,map_cons,sum_cons,length_cons,Nat.mul_succ] at ih ⊢
      omega
  simpa using q _ (fun _ i => i)

theorem seven_charge (h : first x = lastV x) (l : 8 ≤ x.length) :
    risk7 x + reserve6 x ≤ pay penalty (windows 7 x) := by
  have z := charged_period (from_border (x:=x) (p:=7) (by omega) h)
  have t : reserve6 x ≤ max (150-13*x.length) (if x.length ≤ 9 then 10 else 0) := by
    unfold reserve6 risk6
    repeat' first | omega | split
  unfold risk7 closedCost
  by_cases a : 14 ≤ x.length
  · rw [ite_eq_right (by omega : ¬ x.length ≤ 9)] at t
    omega
  rcases (show x.length=8 ∨ x.length=9 ∨ x.length=10 ∨ x.length=11 ∨ x.length=12 ∨
    x.length=13 by omega) with e|e|e|e|e|e <;> rw [e] at z t ⊢ <;>
    simp [weight,h] at z t ⊢ <;> omega

theorem six_charge (l : 8 ≤ x.length) : reserve6 x ≤ pay penalty (windows 7 x) := by
  have t : risk6 x ≤ pay penalty (windows 7 x) := by
    unfold risk6
    split
    next e =>
      have z := charged_period (from_border (x:=x) (p:=6) (by omega) e)
      by_cases a : 12 ≤ x.length
      · omega
      rcases (show x.length=8 ∨ x.length=9 ∨ x.length=10 ∨ x.length=11 by omega) with
        f|f|f|f <;> rw [f] at z ⊢ <;> simp [weight] at z ⊢ <;> omega
    split
    next e =>
      have z := charged_period (from_border (x:=x) (p:=5) (by omega) e)
      by_cases a : 10 ≤ x.length
      · omega
      rcases (show x.length=8 ∨ x.length=9 by omega) with f|f <;>
        rw [f] at z ⊢ <;> simp [weight] at z ⊢ <;> omega
    omega
  unfold reserve6
  split
  · split
    next e => have := charged_period e;simp [weight] at this;omega
    split
    next e => have := charged_period e;simp [weight] at this;omega
    omega
  omega

theorem raw_charge (l : Long L) :
    pay risk7 L + pay reserve6 L ≤ pay penalty (L.flatMap (windows 7)) := by
  induction L with
  | nil => simp [pay]
  | cons a L ih =>
    have g := l _ (mem_cons_self ..)
    have h : risk7 a + reserve6 a ≤ pay penalty (windows 7 a) := by
      by_cases e : first a = lastV a
      · exact seven_charge e g
      simpa [risk7,closedCost,e] using six_charge g
    specialize ih (fun _ i => l _ (mem_cons_of_mem _ i))
    simp only [flatMap_cons,pay,map_cons,sum_cons,map_append,sum_append] at ih h ⊢
    omega

theorem periodic_bound (nd : I.Nodup) (u : Uniform I) (c : Covers I opt) (run : Run I [g]) :
    12*g.length + 104 ≤ 25*opt.length + pay penalty I := by
  obtain ⟨L,r,t⟩ := split_any nd u run
  obtain ⟨M,s,m,b⟩ := divide t r.2
  have := reduced_bound nd r (M:=M) ⟨s,m⟩ c (long_opt run u c) b
  have := save_stage s r.1.1
  have q := raw_charge r.1.1
  rw [←pay_perm r.1.2] at q
  omega

theorem no_short_period (nd : I.Nodup) (u : Uniform I) (c : Covers I opt) (run : Run I [g])
    (no : ∀ x ∈ I, ∀ p, 1 ≤ p → p ≤ 6 → ¬Period p x) :
    12*g.length + 104 ≤ 25*opt.length := by
  have h := periodic_bound nd u c run
  have e : pay penalty I = 0 := by
    clear nd u c run h
    induction I with
    | nil => rfl
    | cons a I ih =>
      have q := no a (mem_cons_self ..)
      specialize ih (fun _ i => no _ (mem_cons_of_mem _ i))
      have z : penalty a = 0 := by unfold penalty;grind
      simp only [pay,map_cons,sum_cons,z] at ih ⊢
      omega
  omega
end Overlap.Ordered
