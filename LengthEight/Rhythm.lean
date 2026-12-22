import LengthEight.Passages
open List
namespace Overlap.Stars.Passage
variable {d e i j n k : Nat} {x y w z : W}

def Small (d : Nat) := d = 3 ∨ d = 4
def Cycle (d : Nat) (w : W) :=
  ∀ i j : Nat, i < w.length → j < w.length → i%d = j%d → w[i]? = w[j]?
def Regular (x : W) := ∃ d, Small d ∧ Cycle d x

def At (x z : W) (i : Nat) :=
  i+z.length ≤ x.length ∧ ∀ t, t < z.length → x[i+t]? = z[t]?

theorem at_of_eq {a b : W} (h : a++z++b = x) : At x z a.length := by
  subst x
  refine ⟨by simp,?_⟩
  intro t l
  simp only [append_assoc,getElem?_append_right (by omega : a.length ≤ a.length+t),
    Nat.add_sub_cancel_left,getElem?_append_left l]

theorem periodic (p : Cycle d x) (a : At x z i) : Cycle d z := by
  intro u v m l h
  rw [←a.2 _ m,←a.2 _ l]
  have := a.1
  apply p _ _ (by omega) (by omega)
  rw [Nat.add_mod,i.add_mod v d,h]

theorem constant6 (p : Cycle 3 z) (q : Cycle 4 z) (l : 6 ≤ z.length) :
    ∀ t, t < 4 → z[t]? = z[0]? := by
  have t0 := p 3 0 (by omega) (by omega) rfl
  have t1 := p 1 4 (by omega) (by omega) rfl
  have t2 := p 2 5 (by omega) (by omega) rfl
  have t3 := q 4 0 (by omega) (by omega) rfl
  have t4 := q 5 1 (by omega) (by omega) rfl
  intro t b
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl|rfl <;> grind

theorem repeat_at (h : Small d) (p : Cycle d x) (a : At x z i)
    (l : d ≤ z.length) (m : i ≤ 12) {t : Nat} (lt : t < x.length) :
    x[t]? = z[(t+12-i)%d]? := by
  have k : (t+12-i)%d < d := Nat.mod_lt _ (by rcases h with rfl|rfl <;> decide)
  have := a.1
  rw [←a.2 _ (by omega)]
  apply p _ _ lt (by omega)
  rcases h with rfl|rfl <;> omega

theorem uniform_at (h : Small d) (p : Cycle d x) (a : At x z i)
    (l : 6 ≤ z.length) (m : i ≤ 12) (q : ∀ t, t < 4 → z[t]? = z[0]?) :
    ∀ t, t < x.length → x[t]? = z[0]? := by
  intro t lt
  rw [repeat_at h p a (by unfold Small at h;omega) m lt]
  apply q
  rcases h with rfl|rfl <;> omega

theorem diff_equal (h : Small d) (u : Small e) (ne : d ≠ e)
    (p : Cycle d x) (q : Cycle e y) (a : At x z i) (b : At y z j)
    (l : 6 ≤ z.length) (m : i ≤ 12) (r : j ≤ 12) :
    (∀ t, t < x.length → x[t]? = z[0]?) ∧ (∀ t, t < y.length → y[t]? = z[0]?) := by
  have c : ∀ t, t < 4 → z[t]? = z[0]? := by
    have f := periodic p a
    have g := periodic q b
    rcases h with rfl|rfl <;> rcases u with rfl|rfl
    · contradiction
    · exact constant6 f g l
    · exact constant6 g f l
    contradiction
  exact ⟨uniform_at h p a l m c,uniform_at u q b l r c⟩

theorem prepend {a : Nat} (l : 7 ≤ x.length) (h : Small d) (p : Cycle d x)
    (q : Cycle d (a::x.take 7)) : Cycle d (a::x) := by
  have s : 0 < d ∧ d ≤ 4 := by unfold Small at h;omega
  have f : (a::x)[0]? = (a::x)[d]? := by
    have m := q 0 d (by simp) (by simp [l];omega) (by rcases h with rfl|rfl <;> decide)
    cases d with
    | zero => contradiction
    | succ d => simpa [getElem?_take_of_lt (show d < 7 by omega)] using m
  have aux (i j : Nat) (m : i+1 < (a::x).length) (n : j+1 < (a::x).length)
      (eq : (i+1)%d = (j+1)%d) : (a::x)[i+1]? = (a::x)[j+1]? := by
    simp at m n
    exact p i j m n (by rcases h with rfl|rfl <;> omega)
  intro i j m n eq
  cases i <;> cases j
  · rfl
  · rw [f]
    cases d with
    | zero => omega
    | succ d => apply aux _ _ (by simp;omega) n;simpa using eq
  · rw [f]
    cases d with
    | zero => omega
    | succ d => apply aux _ _ m (by simp;omega);simpa using eq
  · exact aux _ _ m n eq

theorem regular_trail (l : 7 < w.length) (reg : ∀ x ∈ windows 7 w, Regular x) :
    Regular w := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    rw [length_cons] at l
    rw [front a (by omega)] at reg
    obtain ⟨e,u,q⟩ := reg _ (mem_cons_self ..)
    by_cases b : 7 < w.length
    · obtain ⟨d,h,p⟩ := ih b (fun _ m => reg _ (mem_cons_of_mem _ m))
      refine ⟨d,h,prepend (Nat.le_of_lt b) h p ?_⟩
      by_cases k : d=e
      · exact k.symm ▸ q
      have A : At w (w.take 7) 0 := at_of_eq (a:=[]) (b:=w.drop 7) (by simp)
      have B : At (a::w.take 7) (w.take 7) 1 := at_of_eq (a:=[a]) (b:=[]) (by simp)
      have f := (diff_equal h u k p q A B (by simp;omega) (by decide) (by decide)).2
      exact fun i j m n _ => (f i m).trans (f j n).symm
    have eq : w.take 7 = w := take_of_length_le (by omega)
    rw [eq] at q
    exact ⟨_,u,q⟩

theorem short_cycle (p : Cycle d w) (h : Small d) (n : (windows 7 w).Nodup) :
    w.length ≤ d+7 := by
  apply Nat.le_of_not_gt
  intro b
  have eq : w.take 8 = (w.drop d).take 8 := by
    apply ext_getElem?;intro t
    by_cases l : t < 8
    · rw [getElem?_take_of_lt l,getElem?_take_of_lt l,getElem?_drop]
      exact p _ _ (by omega) (by omega) (by rcases h with rfl|rfl <;> omega)
    rw [getElem?_eq_none (by simp;omega),getElem?_eq_none (by simp;omega)]
  have ne := pairwise_iff_getElem.mp n 0 d (by simp;omega) (by simp;omega) (by unfold Small at h;omega)
  apply ne
  simpa [windows] using eq
end Overlap.Stars.Passage
