import LengthEight.ExactSteps
open List
namespace Overlap.Ordered
open Stars Stars.Passage
variable {I J L : Bag} {x y g opt : W} {f : W → Nat} {A : List Nat} {d : Nat}

/-- The bound can use asymmetric cuts. Opposite directions have separate prices. -/
def Cuts (I : Bag) (f : W → Nat) (left right : Nat → Nat) :=
  ∀ x ∈ I, ∀ y ∈ I, f x ≠ f y → right (f x) + left (f y) ≤ gap x y

def dues (left right : Nat → Nat) (A : List Nat) :=
  (A.map (fun i => left i + right i)).sum

variable {left right : Nat → Nat}

theorem last_change (_bl : ∀ i, left i ≤ d) (br : ∀ i, right i ≤ 104-d)
    (p : Cuts (x::J) f left right) (nd : A.Nodup) (s : A ⊆ (x::J).map f) :
    dues left right A ≤ left (f x) + (104-d) + sumPath gap (x::J) := by
  induction J generalizing A x with
  | nil =>
    by_cases a : f x ∈ A
    · have t := (perm_cons_erase a).length_eq
      have : A.length ≤ 1 := by simpa using nd.length_le_of_subset s
      have k : A.erase (f x) = [] := by apply length_eq_zero_iff.mp;simp at t;omega
      have z := perm_cons_erase a
      rw [k] at z
      have q := z.eq_singleton
      rw [q]
      simp [dues,sumPath];have := br (f x);omega
    have q : A=[] := eq_nil_iff_forall_not_mem.mpr (by
      intro i m
      have := s m
      simp at this;exact a (this ▸ m))
    simp [q,dues]
  | cons y J ih =>
    have h : Cuts (y::J) f left right := fun _ i _ j =>
      p _ (mem_cons_of_mem _ i) _ (mem_cons_of_mem _ j)
    by_cases k : f x = f y
    · have t : A ⊆ (y::J).map f := by
        intro i m
        rcases mem_cons.mp (s m) with rfl|b
        · rw [k];exact mem_map_of_mem (mem_cons_self ..)
        exact b
      have := ih h nd t
      rw [sumPath,k];omega
    have z := p x (mem_cons_self ..) y (mem_cons_of_mem _ (mem_cons_self ..)) k
    have t : A.erase (f x) ⊆ (y::J).map f := by
      intro i m
      rcases mem_cons.mp (s (erase_subset m)) with rfl|b
      · exact False.elim (nd.not_mem_erase m)
      exact b
    have := ih h (nd.erase _) t
    have l : dues left right A ≤ left (f x) + right (f x) + dues left right (A.erase (f x)) := by
      by_cases a : f x ∈ A
      · have v := ((perm_cons_erase a).map (fun i => left i + right i))
        have q : ∀ B C : List Nat, B.Perm C → B.sum = C.sum := by
          intro B C t
          induction t with
          | nil => rfl
          | cons x _ ih => simp [ih]
          | swap => simp;omega
          | trans _ _ i j => exact i.trans j
        exact Nat.le_of_eq (q _ _ v)
      rw [erase_of_not_mem a];omega
    rw [sumPath];omega

def CutTest (I : Bag) := ∃ f left right d A, d ≤ 104 ∧ (∀ i, left i ≤ d) ∧
    (∀ i, right i ≤ 104-d) ∧ Cuts I f left right ∧ A.Nodup ∧ A ⊆ I.map f ∧
    pay penalty I ≤ dues left right A

theorem cuts_pass (q : CutTest I) (p : I.Perm J) : pay penalty I ≤ 104 + sumPath gap J := by
  obtain ⟨f,l,r,d,A,a,b,c,h,n,s,u⟩ := q
  cases J with
  | nil => have := p.eq_nil;subst I;simp [pay]
  | cons x J =>
    have t : Cuts (x::J) f l r := fun _ i _ j => h _ (p.mem_iff.mpr i) _ (p.mem_iff.mpr j)
    have v := last_change b c t n (fun _ m => (p.map f).mem_iff.mp (s m))
    have := b (f x)
    omega

theorem path_result (nd : I.Nodup) (u : Uniform I) (run : Run I [g]) (c : Covers I opt)
    (p : Best I J) (h : pay penalty I ≤ 104 + sumPath gap J) : 12*g.length ≤ 25*opt.length := by
  have := best_length nd u c p
  have := linear_bound nd u run p.1
  omega

theorem cut_bound (nd : I.Nodup) (u : Uniform I) (run : Run I [g]) (c : Covers I opt)
    (q : CutTest I) : 12*g.length ≤ 25*opt.length := by
  obtain ⟨J,p⟩ := best_exists nd u
  exact path_result nd u run c p (cuts_pass q p.1)
end Overlap.Ordered
