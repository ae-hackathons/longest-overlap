import LengthEight.Blended
open List
namespace Overlap.Ordered
open Stars Stars.Passage Stars.Exchange
variable {I L M : Bag} {x y g opt : W}

def risk7 (x : W) := min (closedCost x) (175-13*x.length)

theorem reduced_bound (nd : I.Nodup) (r : Ready I L) (s : Stopped L M)
    (c : Covers I opt) (pos : 7 ≤ opt.length) (run : Run M [g]) :
    12*g.length + 104 ≤ 25*opt.length + pay risk7 L + pay risk6 M := by
  obtain ⟨F,h,v⟩ := funded_bound (s.1.long r.1.1) s.2 run
  have := floor_mono s.1 h r.1.1
  have := lower25 (raised_lift h L) r.1 nd c pos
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
  have f : ∀ J : Bag, J ⊆ L →
      pay (floorCost F) J ≤ pay (mass25 (raised L F)) J + pay risk7 J := by
    intro J
    induction J with
    | nil => simp [pay]
    | cons a J ih =>
      intro q
      have := b _ (q (mem_cons_self ..))
      specialize ih (fun _ m => q (mem_cons_of_mem _ m))
      simp only [pay,map_cons,sum_cons] at ih ⊢
      omega
  have := f L (fun _ i => i)
  omega

def Period (p : Nat) (w : W) := w.take (w.length-p) = w.drop p
instance (p : Nat) (w : W) : Decidable (Period p w) :=
  inferInstanceAs (Decidable (w.take (w.length-p) = w.drop p))

theorem on_infix {p : Nat} (h : Period p x) (s : y <:+: x) : Period p y := by
  obtain ⟨u,v,rfl⟩ := s
  unfold Period at *
  apply ext_getElem (by simp)
  intro t a b
  rw [length_take] at a
  rw [length_drop] at b
  have i := congrArg (fun z : W => z[u.length+t]?) h
  have lt : u.length+t < (u++(y++v)).length-p := by simp;omega
  simp only [getElem?_take_of_lt lt,getElem?_drop,
    show p+(u.length+t)=u.length+(p+t) by omega,append_assoc,
    getElem?_append_right (by omega : u.length ≤ u.length+t),
    getElem?_append_right (by omega : u.length ≤ u.length+(p+t)),
    Nat.add_sub_cancel_left,getElem?_append_left (by omega : t < y.length),
    getElem?_append_left (by omega : p+t < y.length),
    getElem?_eq_getElem (by omega : t < y.length),
    getElem?_eq_getElem (by omega : p+t < y.length)] at i
  rw [getElem_take,getElem_drop]
  exact Option.some.inj i

theorem from_border {p : Nat} (l : p ≤ x.length)
    (e : x.take p = x.drop (x.length-p)) : Period (x.length-p) x := by
  unfold Period
  rw [show x.length-(x.length-p)=p by omega,e]

def reserve6 (x : W) := max (risk6 x)
  (if x.length ≤ 9 then (if Period 4 x then 10 else if Period 5 x then 4 else 0) else 0)

theorem save_merged {a b v : W} (k : v.length=6)
    (l : 8 ≤ (a++v).length) (r : 8 ≤ (v++b).length) :
    reserve6 (a++v++b) ≤ reserve6 (a++v) + reserve6 (v++b) := by
  let x := a++v++b
  have f : x.length + 6 = (a++v).length + (v++b).length := by simp [x,k];omega
  have u : a++v <:+: x := (prefix_append ..).isInfix
  have w : v++b <:+: x := by unfold x;rw [append_assoc];exact (suffix_append ..).isInfix
  change reserve6 x ≤ _
  by_cases high : pre x = post x
  · have p := from_border (p:=6) (x:=x) (by omega) high
    have i := on_infix p u
    have j := on_infix p w
    unfold reserve6
    rw [risk6,ite_eq_left high]
    by_cases e : x.length=10
    · rw [show x.length-6=4 by omega] at i j
      rw [ite_eq_left (by omega : (a++v).length ≤ 9),ite_eq_left (by omega : (v++b).length ≤ 9),
        ite_eq_left i,ite_eq_left j]
      split <;> omega
    by_cases d : x.length=11
    · rw [show x.length-6=5 by omega] at i j
      rw [ite_eq_left (by omega : (a++v).length ≤ 9),ite_eq_left (by omega : (v++b).length ≤ 9),
        ite_eq_left i,ite_eq_left j]
      repeat' first | omega | split
    rw [ite_eq_right (by omega : ¬ x.length ≤ 9)]
    omega
  rw [reserve6,risk6,ite_eq_right high,ite_eq_right (by omega : ¬x.length ≤ 9)]
  split <;> omega

theorem save_stage (s : Stage 6 L M) (l : Long L) : pay risk6 M ≤ pay reserve6 L := by
  have q : pay risk6 M ≤ pay reserve6 M := by
    clear s l
    induction M with
    | nil => simp [pay]
    | cons a M ih =>
      simp only [pay,map_cons,sum_cons] at ih ⊢
      have : risk6 a ≤ reserve6 a := Nat.le_max_left ..
      omega
  apply Nat.le_trans q
  clear q
  induction s with
  | perm p => exact Nat.le_of_eq (pay_perm p.symm)
  | trans t _ i j => exact Nat.le_trans (j (t.long l)) (i l)
  | join a v b L e =>
    have u := save_merged e (l _ (mem_cons_self ..)) (l _ (mem_cons_of_mem _ (mem_cons_self ..)))
    simp only [pay,map_cons,sum_cons];omega
end Overlap.Ordered
