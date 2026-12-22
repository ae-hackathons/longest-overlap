import LengthEight.PeriodicBound
open List
namespace Overlap.Ordered
open Stars Stars.Passage Stars.Exchange
variable {I L M J : Bag} {x y v opt g : W} {F : W → Nat}

def slack (F : W → Nat) (x y : W) :=
  175 + F (lastV x) - (25*ov x y + F (first y))
def gap (x y : W) := 104 - 25*ov x y

theorem transfer_step (h : Lift25 71 F) (a : x.length=8) (b : y.length=8) :
    25*ov x y + F (first y) ≤ 175 + F (lastV x) := by
  obtain ⟨m,u,p,q,l⟩ := overlap a b
  obtain ⟨r,e⟩ := q
  have t := congrArg length e
  rw [length_append,b] at t
  let z := lastV x ++ r.take (7-u.length)
  have f : first z = lastV x := by
    unfold z first
    rw [take_append_of_le_length (by simp [lastV,a])]
    exact take_of_length_le (by simp [lastV,a])
  have k : z.length + ov x y = 14 := by simp [z,lastV,a,l];omega
  have p' : lastV z = first y := by
    have u' : u <:+ lastV x := by
      rcases suffix_or_suffix_of_suffix p (show lastV x <:+ x from drop_suffix ..) with s|s
      · exact s
      have g := s.length_le
      rw [lastV,length_drop,a] at g
      rw [s.eq_of_length (by simp [lastV,a];omega)]
      exact suffix_refl _
    obtain ⟨w,d⟩ := u'
    have g := congrArg length d
    simp only [length_append,lastV,length_drop,a] at g
    unfold lastV first
    rw [show z.length-7 = w.length by omega]
    unfold z
    rw [←d,append_assoc,drop_left,←e,take_append,take_of_length_le (by omega : u.length ≤ 7)]
  have t := telescope25 h (x:=z) (by omega)
  rw [f,p'] at t
  omega

theorem slack_path (h : Lift25 71 F) (u : Uniform (x::J)) :
    pay (toll25 F) (x::J) + 25*gain (x::J) + sumPath (slack F) (x::J) + 175 ≤
      200*(x::J).length + F (first x) := by
  induction J generalizing x with
  | nil =>
    have k := h.2 x (u x (mem_cons_self ..))
    simp [pay,toll25,gain,sumPath];omega
  | cons y J ih =>
    have t : Uniform (y::J) := fun _ m => u _ (mem_cons_of_mem _ m)
    have a := u _ (mem_cons_self ..)
    have b := t _ (mem_cons_self ..)
    have k := h.2 x a
    have := transfer_step h a b
    specialize ih t
    simp only [pay,map_cons,sum_cons,gain,sumPath,length_cons] at ih ⊢
    unfold toll25 slack at *
    omega

theorem slack_lower (h : Lift25 71 F) (r : Decomp I L) (u : Uniform I) (p : I.Perm J)
    (ne : I ≠ []) :
    pay (mass25 F) L + 104 + 25*gain J + sumPath (slack F) J ≤ 200*I.length := by
  have e : pay (mass25 F) L = pay (toll25 F) I := by
    rw [pay_perm r.2]
    clear ne p u r
    induction L with
    | nil => simp [pay]
    | cons w L ih => simp [mass25,pay] at ih ⊢;exact ih
  rw [e,pay_perm p,p.length_eq]
  cases J with
  | nil => exact False.elim (ne p.eq_nil)
  | cons x A =>
    have := h.1 (first x)
    have := slack_path h (move_uniform u p)
    omega

theorem gap_le (h : Lift25 71 F) (J : Bag) :
    sumPath gap J ≤ sumPath (slack F) J := by
  induction J with
  | nil => exact Nat.le_refl _
  | cons x J ih =>
    cases J with
    | nil => exact Nat.le_refl _
    | cons y J =>
      have := h.1 (first y)
      simp only [sumPath] at ih ⊢
      unfold gap slack at ih ⊢;omega

theorem lower_floor (r : Ready I L) (h : Lift6 F) :
    pay (floorCost F) L ≤ pay (mass25 (raised L F)) L + pay risk7 L := by
  have b : ∀ x ∈ L, floorCost F x ≤ mass25 (raised L F) x + risk7 x := by
    intro w i
    have e := raised_eq r h i
    have := closed_le h w
    have t := telescope25 (raised_lift h L) (x:=w) (Nat.le_of_lt (r.1.1 _ i))
    unfold floorCost risk7
    by_cases a : first w = lastV w
    · rw [a] at t;omega
    simp [closedFee,a] at e
    omega
  suffices ∀ J : Bag, J ⊆ L →
      pay (floorCost F) J ≤ pay (mass25 (raised L F)) J + pay risk7 J from this L (fun _ i => i)
  intro J
  induction J with
  | nil => simp [pay]
  | cons a J ih =>
    intro q
    have := b _ (q (mem_cons_self ..))
    specialize ih (fun _ m => q (mem_cons_of_mem _ m))
    simp only [pay,map_cons,sum_cons] at ih ⊢
    omega

theorem ordered_bound (r : Ready I L) (s : Stopped L M) (run : Run M [g])
    (u : Uniform I) (p : I.Perm J) (ne : I ≠ []) :
    ∃ F, Lift6 F ∧
      12*g.length + 104 + 25*gain J + sumPath (slack (raised L F)) J ≤
      200*I.length + pay risk7 L + pay risk6 M := by
  obtain ⟨F,h,v⟩ := funded_bound (s.1.long r.1.1) s.2 run
  have := floor_mono s.1 h r.1.1
  have := lower_floor r h
  have := slack_lower (raised_lift h L) r.1 u p ne
  exact ⟨F,h,by omega⟩

theorem linear_bound (nd : I.Nodup) (u : Uniform I) (run : Run I [g]) (p : I.Perm J) :
    12*g.length + 104 + 25*gain J + sumPath gap J ≤ 200*I.length + pay penalty I := by
  obtain ⟨L,r,t⟩ := split_any nd u run
  obtain ⟨M,s,m,b⟩ := divide t r.2
  obtain ⟨F,h,v⟩ := ordered_bound r ⟨s,m⟩ b u p (nonempty run u)
  have := gap_le (raised_lift h L) J
  have := save_stage s r.1.1
  have q := raw_charge r.1.1
  rw [←pay_perm r.1.2] at q
  omega
end Overlap.Ordered
