import LengthEight.Tiny
open List
namespace Overlap.Stars

/-- Distances still requiring a separate argument, with p ≤ q. -/
def Crowded (p q d : Nat) :=
  (p = 1 ∧ ((q = 5 ∧ d < 4) ∨ (q = 6 ∧ d < 3))) ∨
  (p = 2 ∧ 5 ≤ q ∧ d < 3) ∨
  (p = 3 ∧ (q = 4 ∨ q = 5) ∧ d < 3) ∨
  (4 ≤ p ∧ p < q ∧ d = 0)
def Clear (p q d : Nat) := ¬ Crowded (min p q) (max p q) d
variable {x y h : W} {p q i d : Nat} {a b : Account}

theorem constraints (a : ClosedAt 7 x) (b : ClosedAt 7 y)
    (l : x.length = p+7) (m : y.length = q+7) (k : 0 < p) (r : 0 < q)
    (f : ∀ n, n+d ≤ 7 → Share x y n) (no : ¬ CommonEdge x y) :
    (p ∣ q → 7 < q+d) ∧ (p=2 → q=3 → 7 < 4+d) := by
  constructor
  · intro e
    exact Nat.lt_of_not_ge (fun v => no (divides a b l m k r e (f _ v)))
  rintro rfl rfl
  exact Nat.lt_of_not_ge (fun v => no (two_three a b l m (f _ v)))

theorem collision (a : ClosedAt 7 x) (b : ClosedAt 7 y)
    (l : x.length = p+7) (m : y.length = q+7) (k : 0 < p) (r : 0 < q)
    (s : Share x y 7) (no : ¬ CommonEdge x y) :
    7 < p+q ∧ ¬ (p=3 ∧ q=5) := by
  obtain ⟨u,v,g,h,f⟩ := normal_pair a b l m k r s
  have diff : x[u+7]? ≠ y[v+7]? := by
    intro e
    apply no
    apply same_edge (i:=u) (j:=v) (by omega) (by omega)
    intro t ht
    by_cases eq : t = 7
    · rw [eq];exact e
    exact f _ (by omega)
  have R (i : Nat) (e : i+p ≤ 7) : x[u+(i+p)]? = x[u+i]? :=
    run_step a l g (by omega)
  have S (i : Nat) (e : i+q ≤ 7) : y[v+(i+q)]? = y[v+i]? :=
    run_step b m h (by omega)
  constructor
  · apply Nat.lt_of_not_ge
    intro bnd
    apply diff
    have z := R (7-p) (by omega)
    have t := S (7-q) (by omega)
    rw [Nat.sub_add_cancel (show p ≤ 7 by omega)] at z
    rw [Nat.sub_add_cancel (show q ≤ 7 by omega)] at t
    rw [z,t,f _ (by omega),←f (7-q) (by omega),
      show 7-p=7-p-q+q by omega,show 7-q=7-p-q+p by omega,
      S _ (by omega),R _ (by omega),f _ (by omega)]
  rintro ⟨rfl,rfl⟩
  apply diff
  calc
    x[u+7]? = x[u+4]? := R 4 (by decide)
    _ = x[u+1]? := R 1 (by decide)
    _ = y[v+1]? := f 1 (by decide)
    _ = y[v+6]? := (S 1 (by decide)).symm
    _ = x[u+6]? := (f 6 (by decide)).symm
    _ = x[u+3]? := R 3 (by decide)
    _ = x[u+0]? := R 0 (by decide)
    _ = y[v+0]? := f 0 (by decide)
    _ = y[v+5]? := (S 0 (by decide)).symm
    _ = x[u+5]? := (f 5 (by decide)).symm
    _ = x[u+2]? := R 2 (by decide)
    _ = y[v+2]? := f 2 (by decide)
    _ = y[v+7]? := (S 2 (by decide)).symm

set_option maxHeartbeats 800000 in
theorem weighted_calc {s tax : Nat} (k : 1 ≤ p) (l : p ≤ q) (u : q ≤ 6)
    (f : p ∣ q → 7 < q+d) (v : p=2 → q=3 → 7 < 4+d)
    (adj : d ≤ 1 → 14 ≤ p+q+s)
    (no : d=0 → 7 < p+q ∧ ¬ (p=3 ∧ q=5)) (e : Crowded p q d → 25 ≤ tax) :
    168 ≤ 13*(p+q) + 6*s + 26*d + tax := by
  have same : p=q → 7 < q+d := fun w => f (by rw [w];exact Nat.dvd_refl _)
  by_cases h : p = 1
  · have := f (h.symm ▸ Nat.one_dvd q)
    unfold Crowded at e;omega
  by_cases b : p = 2
  · have z : q = 4 ∨ q = 6 → 7 < q+d := by
      intro t
      apply f
      rw [b]
      rcases t with rfl|rfl <;> decide
    unfold Crowded at e;omega
  by_cases c : p = 3
  · have z : q = 6 → 7 < q+d := by
      intro t
      apply f
      rw [c,t];decide
    unfold Crowded at e;omega
  unfold Crowded at e
  omega

theorem taxed_arc {tax : Nat} (ca : ClosedAt 7 a.word) (cb : ClosedAt 7 b.word)
    (la : a.word.length=p+7) (lb : b.word.length=q+7)
    (kp : 1 ≤ p) (kq : 1 ≤ q) (up : p ≤ 6) (uq : q ≤ 6)
    (x : Spot h a.word i) (y : Spot h b.word (i+d))
    (sf : Safe a b) (di : Apart a b) (cl : Crowded (min p q) (max p q) d → 25 ≤ tax) :
    350 ≤ 13*(a.word.length+b.word.length) + 6*(a.cost+b.cost) + 26*d + tax := by
  have no : ¬ CommonEdge a.word b.word := by
    rintro ⟨e,j,m⟩
    exact di e j m
  have adj := fun e => near ca cb la lb kp kq x y e sf
  by_cases e : p ≤ q
  · obtain ⟨f,v⟩ := constraints ca cb la lb kp kq (fun _ l => common x y l) no
    rw [Nat.min_eq_left e,Nat.max_eq_right e] at cl
    have := weighted_calc kp e uq f v (s:=a.cost+b.cost) (fun z => by have := adj z;omega)
      (fun z => collision ca cb la lb kp kq (common x y (by omega)) no) cl
    omega
  have g : q ≤ p := by omega
  obtain ⟨f,v⟩ := constraints cb ca lb la kq kp (d:=d) (fun _ l => (common x y l).symm)
    (by rintro ⟨t,u,w⟩;exact di t w u)
  rw [Nat.min_eq_right g,Nat.max_eq_left g] at cl
  have := weighted_calc kq g up f v (s:=a.cost+b.cost) (fun z => by have := adj z;omega)
    (fun z => collision cb ca lb la kq kp (common x y (by omega)).symm (by rintro ⟨t,u,w⟩;exact di t w u)) cl
  omega
theorem arc (ca : ClosedAt 7 a.word) (cb : ClosedAt 7 b.word)
    (la : a.word.length=p+7) (lb : b.word.length=q+7)
    (kp : 1 ≤ p) (kq : 1 ≤ q) (up : p ≤ 6) (uq : q ≤ 6)
    (x : Spot h a.word i) (y : Spot h b.word (i+d))
    (sf : Safe a b) (di : Apart a b) (cl : Clear p q d) :
    350 ≤ 13*(a.word.length+b.word.length) + 6*(a.cost+b.cost) + 26*d := by
  have := taxed_arc (tax:=0) ca cb la lb kp kq up uq x y sf di (fun t => (cl t).elim)
  omega
end Overlap.Stars
