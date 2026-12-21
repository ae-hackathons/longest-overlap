import LengthEight.Supremum
open List
namespace Overlap

def pay (f : W → Nat) (L : Bag) := (L.map f).sum
def Lift (f : W → Nat) (d : Nat) :=
  (∀ z, f z ≤ d) ∧ (∀ x : W, x.length = 8 → f (lastV x) ≤ 1 + f (first x))
def toll (f : W → Nat) (x : W) := 1 + f (first x) - f (lastV x)
def mass (f : W → Nat) (x : W) := pay (toll f) (windows 7 x)
variable {I L M : Bag} {f : W → Nat} {d : Nat} {x opt g : W}

theorem pay_perm (h : L.Perm M) : pay f L = pay f M := by
  unfold pay
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp;omega
  | trans _ _ u v => exact u.trans v

theorem pay_sub (nd : L.Nodup) (sub : L ⊆ M) : pay f L ≤ pay f M := by
  induction L generalizing M with
  | nil => simp [pay]
  | cons x xs ih =>
    obtain ⟨no,n⟩ := nodup_cons.mp nd
    have m := sub (mem_cons_self ..)
    have aux : xs ⊆ M.erase x := by
      intro y hy
      have ne : y ≠ x := by rintro rfl;contradiction
      exact (mem_erase_of_ne ne).mpr (sub (mem_cons_of_mem _ hy))
    rw [pay_perm (perm_cons_erase m)]
    exact Nat.add_le_add_left (ih n aux) _

theorem telescope (h : Lift f d) (l : 7 ≤ x.length) :
    mass f x + f (lastV x) + 7 = x.length + f (first x) := by
  induction x with
  | nil => contradiction
  | cons a x ih =>
    by_cases v : 7 ≤ x.length
    · obtain ⟨e,j,k⟩ := head_edge a v
      have u := h.2 (a::x.take 7) (by simp [v])
      rw [e,j] at u
      have y := ih v
      unfold mass pay at y ⊢
      rw [front a v,map_cons,sum_cons,toll,e,j,k,length_cons];omega
    · have e : (a::x).length = 7 := by simp at l ⊢;omega
      have y : lastV (a::x) = first (a::x) := by
        unfold lastV first
        rw [e,Nat.sub_self,drop_zero,←e,take_length]
      rw [y,mass,short (Nat.le_of_eq e),e]
      simp [pay,Nat.add_comm]

theorem lower_mass (h : Lift f d) (nd : I.Nodup) (u : ∀ x ∈ I, x.length = 8)
    (c : Covers I opt) (pos : 7 ≤ opt.length) :
    pay (toll f) I + 7 ≤ opt.length + d := by
  have e : I ⊆ windows 7 opt := fun _ m => win_iff.mpr ⟨u _ m,c _ m⟩
  have l := pay_sub (f:=toll f) nd e
  have y := telescope h pos
  have := h.1 (first opt)
  unfold mass at y;omega

theorem pay_windows (p : Decomp I L) : pay (toll f) I = pay (mass f) L := by
  rw [pay_perm p.2]
  clear p
  induction L with
  | nil => rfl
  | cons w L ih => simp [mass,pay] at ih ⊢;exact ih

theorem certifies (r : Run L [g]) (p : Decomp I L) (nd : I.Nodup)
    (c : Covers I opt) (pos : 7 ≤ opt.length)
    (bound : ∀ T : List Account, T.map Account.word = L → T.Pairwise Safe →
      ∃ f d, Lift f d ∧ d ≤ 7 ∧
       12*letters T ≤ 25*pay (mass f) L + 6*total Account.cost T) :
    12*g.length ≤ 25*opt.length := by
  obtain ⟨T,e,s,y⟩ := ledger r
  obtain ⟨f,d,h,u,m⟩ := bound _ e s
  have uniform : ∀ w ∈ I, w.length = 8 := by
    intro w hw
    obtain ⟨_,_,a⟩ := mem_flatMap.mp (p.2.mem_iff.mp hw)
    exact (win_iff.mp a).1
  have k := lower_mass h nd uniform c pos
  rw [pay_windows p] at k
  unfold letters at m
  omega
end Overlap
