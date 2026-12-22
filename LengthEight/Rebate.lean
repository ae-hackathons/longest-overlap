import LengthEight.Pairs
open List
namespace Overlap.Stars.Passage
open Exchange
variable {T : List Account} {a b : Account} {l r k : Nat} {u v : Prop}
set_option maxHeartbeats 1200000

theorem shortcut6 {x y z : W} (l : y.length = 8) {i j : Nat} (p : Match x y i)
    (q : Match y z j) (k : 11 ≤ i+j) : Match x z 3 := by
  obtain ⟨v,i,⟨u,h⟩,m⟩ := p
  obtain ⟨w,⟨t,f⟩,j,n⟩ := q
  have k := congrArg length f
  rw [length_append,l] at k
  have ml := (show v <+: y from ⟨u,h⟩).length_le
  have e : v.drop t.length = w.take (v.length-t.length) := by
    have a : y.take v.length = v := by rw [←h,take_append_of_le_length (by omega),take_length]
    calc
      _ = (y.take v.length).drop t.length := congrArg (drop t.length) a.symm
      _ = _ := by rw [drop_take,←f,drop_left]
  exact ⟨_,(drop_suffix ..).trans i,e.symm ▸ (take_prefix (v.length-t.length) w).trans j,by simp;omega⟩

open Classical in
noncomputable def part (l r : Nat) (short : Bool) (u v : Prop) : Nat :=
  if 6 ≤ l then (if short then (if u then 28 else 22) else 24) else
  if 5 ≤ l then (if u ∨ 2 ≤ r then 21 else 17) else
  if 6 ≤ r then (if 2 ≤ l then 20 else if short then (if v then 8 else 14) else 12) else
  if 5 ≤ r then (if 2 ≤ l then 14 else if v then 7 else 11)
  else if 2 ≤ l+r then 6 else 0

noncomputable def inP (T : List Account) (a : Account) :=
  part a.l a.r (decide (a.word.length=8)) (a.word.length=8 ∧ weakIn T a) (a.word.length=8 ∧ weakOut T a)
noncomputable def outP (T : List Account) (a : Account) :=
  part a.r a.l (decide (a.word.length=8)) (a.word.length=8 ∧ weakOut T a) (a.word.length=8 ∧ weakIn T a)

theorem specP (l r : Nat) (b : Bool) (u v : Prop) : part l r b u v ≤ 28 ∧
    (2 ≤ l+r → 6 ≤ part l r b u v) ∧
    (5 ≤ l → 17 ≤ part l r b u v ∧ (u → 21 ≤ part l r b u v)) ∧
    (5 ≤ r → 7 ≤ part l r b u v ∧ (¬v → 11 ≤ part l r b u v) ∧
      (2 ≤ l → 14 ≤ part l r b u v)) := by
  unfold part
  grind

theorem spec6 (l r : Nat) (b : Bool) (u v : Prop) :
    (6 ≤ l → 22 ≤ part l r b u v ∧ (b=false → 24 ≤ part l r b u v) ∧
      (b=true → u → 28 ≤ part l r b u v)) ∧
    (6 ≤ r → 8 ≤ part l r b u v ∧ (¬v → 12 ≤ part l r b u v) ∧
      (¬v → b=true → 14 ≤ part l r b u v) ∧ (2 ≤ l → 20 ≤ part l r b u v)) := by
  unfold part
  grind

def funds (l : Nat) := if 3 ≤ l ∧ l ≤ 5 then 6*l-2 else 6*l

theorem share_cost (l r : Nat) (b : Bool) (u v : Prop) :
    part l r b u v + part r l b v u ≤ funds l + funds r := by
  unfold part funds
  grind

theorem costP (T : List Account) (a : Account) (f : Sign) :
    (inP T a : Int) + outP T a ≤ weight f a := by
  have x : (funds a.r : Int) ≤ 6*(a.r : Int) + fee f (selectR a) := by
    simp only [funds,selectR,active,decide_eq_true_eq]
    split <;> simp [fee,price] <;> split <;> omega
  have y : (funds a.l : Int) ≤ 6*(a.l : Int) - fee f (selectL a) := by
    simp only [funds,selectL,active,decide_eq_true_eq]
    split <;> simp [fee,price] <;> split <;> omega
  have k : inP T a + outP T a ≤ funds a.l + funds a.r := share_cost ..
  unfold weight Account.cost
  omega

theorem short_indirect (s : T.Pairwise Safe) (nd : (T.map Account.word).Nodup)
    (i : a ∈ T) (j : b ∈ T) (m : Match a.word b.word 5)
    (h : 5 ≤ a.l) (k : 5 ≤ b.r) : 21 ≤ outP T a + inP T b := by
  have p := (specP a.r a.l (decide (a.word.length=8)) (a.word.length=8 ∧ weakOut T a)
    (a.word.length=8 ∧ weakIn T a)).2.2.2 h
  have q := (specP b.l b.r (decide (b.word.length=8)) (b.word.length=8 ∧ weakIn T b)
    (b.word.length=8 ∧ weakOut T b)).2.2.2 k
  unfold outP inP
  by_cases x : a.word.length=8 ∧ weakIn T a
  · obtain ⟨l,z,g,t,v⟩ := x
    obtain ⟨w,r,y,o⟩ := shortcut l v m
    have eq : z.word ≠ b.word := by
      intro eq
      have := unique_acc nd g j eq
      subst z
      unfold Account.cost at t;omega
    have := (safe_of_mem s g j eq).1 _ r y
    unfold cap at this
    unfold Account.cost at t
    have := q.2.2 (by omega)
    omega
  by_cases y : b.word.length=8 ∧ weakOut T b
  · obtain ⟨l,z,g,t,w⟩ := y
    obtain ⟨w,x,y,o⟩ := shortcut l m w
    have ne : a.word ≠ z.word := by
      intro eq
      have := unique_acc nd i g eq
      subst z
      unfold Account.cost at t;omega
    have := (safe_of_mem s i g ne).1 _ x y
    unfold cap at this
    unfold Account.cost at t
    have := p.2.2 (by omega)
    omega
  have := p.2.1 x
  have := q.2.1 y
  omega

theorem long_indirect (s : T.Pairwise Safe) (nd : (T.map Account.word).Nodup)
    (i : a ∈ T) (j : b ∈ T) (m : Match a.word b.word 6)
    (h : 6 ≤ a.l) (k : 6 ≤ b.r) : (if a.word.length=8 ∧ b.word.length=8 then 28 else 24) ≤ outP T a + inP T b := by
  have p := (spec6 a.r a.l (decide (a.word.length=8)) (a.word.length=8 ∧ weakOut T a)
    (a.word.length=8 ∧ weakIn T a)).2 h
  have q := (spec6 b.l b.r (decide (b.word.length=8)) (b.word.length=8 ∧ weakIn T b)
    (b.word.length=8 ∧ weakOut T b)).2 k
  unfold outP inP
  by_cases x : a.word.length=8 ∧ weakIn T a
  · obtain ⟨l,z,g,t,v⟩ := x
    obtain ⟨w,r,y,o⟩ := shortcut6 l v m (by decide)
    have eq : z.word ≠ b.word := by
      intro eq
      have := unique_acc nd g j eq
      subst z
      unfold Account.cost at t;omega
    have := (safe_of_mem s g j eq).1 _ r y
    unfold cap at this
    unfold Account.cost at t
    have := q.2.2.2 (by omega)
    split <;> omega
  by_cases y : b.word.length=8 ∧ weakOut T b
  · obtain ⟨l,z,g,t,w⟩ := y
    obtain ⟨w,x,y,o⟩ := shortcut6 l m w (by decide)
    have ne : a.word ≠ z.word := by
      intro eq
      have := unique_acc nd i g eq
      subst z
      unfold Account.cost at t;omega
    have := (safe_of_mem s i g ne).1 _ x y
    unfold cap at this
    unfold Account.cost at t
    have := p.2.2.2 (by omega)
    split <;> omega
  have := p.2.1 x
  have := q.2.1 y
  split
  next o =>
    have := p.2.2.1 x (by simp [o.1])
    have := q.2.2.1 y (by simp [o.2])
    omega
  omega

def rebate (x y : W) (k : Nat) := if x=y then 0 else if 6 ≤ k then (if x.length=8 ∧ y.length=8 then 28 else 24) else
  if 5 ≤ k then (if x.length=8 ∧ y.length=8 then 21 else 17) else 0

theorem rebate_bound (s : T.Pairwise Safe) (nd : (T.map Account.word).Nodup)
    (i : a ∈ T) (j : b ∈ T) {w : W} (x : w <:+ a.word) (y : w <+: b.word) :
    rebate a.word b.word w.length ≤ outP T a + inP T b := by
  have p := specP a.r a.l (decide (a.word.length=8)) (a.word.length=8 ∧ weakOut T a) (a.word.length=8 ∧ weakIn T a)
  have q := specP b.l b.r (decide (b.word.length=8)) (b.word.length=8 ∧ weakIn T b) (b.word.length=8 ∧ weakOut T b)
  unfold rebate
  split
  · omega
  next ne =>
    have h := (safe_of_mem s i j ne).1 _ x y
    unfold cap at h
    unfold outP inP
    split
    next e =>
      have m : Match a.word b.word 6 := ⟨_,x,y,e⟩
      have w : Match a.word b.word 5 := ⟨_,x,y,by omega⟩
      have t := spec6 a.r a.l (decide (a.word.length=8)) (a.word.length=8 ∧ weakOut T a)
        (a.word.length=8 ∧ weakIn T a)
      have z := spec6 b.l b.r (decide (b.word.length=8)) (b.word.length=8 ∧ weakIn T b)
        (b.word.length=8 ∧ weakOut T b)
      by_cases f : 6 ≤ a.r
      · have d := t.1 f
        by_cases v : b.cost ≤ 1
        · by_cases l : a.word.length=8
          · have := d.2.2 (by simp [l]) ⟨l,b,j,v,w⟩
            split <;> omega
          have := d.2.1 (by simp [l])
          split <;> omega
        unfold Account.cost at v
        have := q.2.1 (by omega)
        split <;> omega
      by_cases g : 6 ≤ b.l
      · have d := z.1 g
        by_cases v : a.cost ≤ 1
        · by_cases l : b.word.length=8
          · have := d.2.2 (by simp [l]) ⟨l,a,i,v,w⟩
            split <;> omega
          have := d.2.1 (by simp [l])
          split <;> omega
        unfold Account.cost at v
        have := p.2.1 (by omega)
        split <;> omega
      exact long_indirect s nd i j m (by omega) (by omega)
    split
    next e =>
      have m : Match a.word b.word 5 := ⟨_,x,y,e⟩
      by_cases f : 5 ≤ a.r
      · have := p.2.2.1 f
        by_cases z : b.cost ≤ 1
        · split
          next t => have := this.2 ⟨t.1,b,j,z,m⟩;omega
          omega
        unfold Account.cost at z
        have := q.2.1 (by omega)
        split <;> omega
      by_cases g : 5 ≤ b.l
      · have := q.2.2.1 g
        by_cases z : a.cost ≤ 1
        · split
          next t => have := this.2 ⟨t.2,a,i,z,m⟩;omega
          omega
        unfold Account.cost at z
        have := p.2.1 (by omega)
        split <;> omega
      have := short_indirect s nd i j m (by omega) (by omega)
      unfold outP inP at this
      split <;> omega
    omega
theorem initial_cap (T : List Account) (a : Account) : inP T a ≤ initialPrice a.word := by
  unfold inP initialPrice part
  grind
end Overlap.Stars.Passage
