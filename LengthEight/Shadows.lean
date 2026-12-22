import LengthEight.Tolls
open List
namespace Overlap.Stars.Passage
variable {T : List Account} {a b c : Account} {x y z : W}

def Match (x y : W) (k : Nat) := ∃ v : W, v <:+ x ∧ v <+: y ∧ k ≤ v.length

theorem shortcut (l : y.length = 8) (p : Match x y 5) (q : Match y z 5) : Match x z 2 := by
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

def weakIn (T : List Account) (a : Account) :=
  ∃ b ∈ T, b.cost ≤ 1 ∧ Match b.word a.word 5
def weakOut (T : List Account) (a : Account) :=
  ∃ b ∈ T, b.cost ≤ 1 ∧ Match a.word b.word 5

open Classical in
noncomputable def rate (l r : Nat) (u v : Prop) : Nat :=
  if 5 ≤ l then (if u then 4 else 3) else
  if 5 ≤ r then (if 2 ≤ l then 3 else if l = 0 ∧ v then 1 else 2)
  else if 2 ≤ l+r then 1 else 0

noncomputable def left (T : List Account) (a : Account) :=
  rate a.l a.r (weakIn T a) (weakOut T a)
noncomputable def right (T : List Account) (a : Account) :=
  rate a.r a.l (weakOut T a) (weakIn T a)

theorem rates_le (l r : Nat) (u v : Prop) :
    rate l r u v + rate r l v u ≤ l+r ∧ rate l r u v ≤ 4 := by
  unfold rate
  grind

theorem rates_spec (l r : Nat) (u v : Prop) :
    (2 ≤ l+r → 1 ≤ rate l r u v) ∧
    (5 ≤ l → 3 ≤ rate l r u v ∧ (u → 4 ≤ rate l r u v)) ∧
    (5 ≤ r → 1 ≤ rate l r u v ∧ (2 ≤ l → 3 ≤ rate l r u v) ∧
        (¬v → 2 ≤ rate l r u v)) := by
  unfold rate
  grind

theorem indirect (s : T.Pairwise Safe) (l : ∀ a ∈ T, a.word.length = 8)
    (unique : ∀ {a b : Account}, a ∈ T → b ∈ T → a.word = b.word → a = b)
    (i : a ∈ T) (j : b ∈ T) (m : Match a.word b.word 5)
    (h : 5 ≤ a.l) (k : 5 ≤ b.r) : 4 ≤ right T a + left T b := by
  have p := (rates_spec a.r a.l (weakOut T a) (weakIn T a)).2.2 h
  have q := (rates_spec b.l b.r (weakIn T b) (weakOut T b)).2.2 k
  unfold right left
  by_cases u : weakIn T a
  · obtain ⟨z,g,t,v⟩ := u
    obtain ⟨w,x,y,o⟩ := shortcut (l _ i) v m
    have eq : z.word ≠ b.word := by
      intro eq
      have := unique g j eq
      subst z
      unfold Account.cost at t;omega
    have := (safe_of_mem s g j eq).1 _ x y
    unfold cap at this
    unfold Account.cost at t
    have := q.2.1 (by omega)
    omega
  by_cases v : weakOut T b
  · obtain ⟨z,g,t,w⟩ := v
    obtain ⟨w,x,y,o⟩ := shortcut (l _ j) m w
    have ne : a.word ≠ z.word := by
      intro eq
      have := (unique i g eq)
      subst z
      unfold Account.cost at t;omega
    have := (safe_of_mem s i g ne).1 _ x y
    unfold cap at this
    unfold Account.cost at t
    have := p.2.1 (by omega)
    omega
  have := p.2.2 u
  have := q.2.2 v
  omega

theorem five_rate (s : T.Pairwise Safe) (l : ∀ a ∈ T, a.word.length = 8)
    (unique : ∀ {a b : Account}, a ∈ T → b ∈ T → a.word = b.word → a = b)
    (i : a ∈ T) (j : b ∈ T) (ne : a.word ≠ b.word) (m : Match a.word b.word 5) :
    4 ≤ right T a + left T b := by
  have p := rates_spec a.r a.l (weakOut T a) (weakIn T a)
  have q := rates_spec b.l b.r (weakIn T b) (weakOut T b)
  have h : 5 ≤ cap a b := by
    obtain ⟨w,x,y,o⟩ := m
    have := (safe_of_mem s i j ne).1 _ x y
    omega
  unfold cap at h
  by_cases e : 5 ≤ a.r
  · unfold right left
    by_cases u : b.cost ≤ 1
    · have := (p.2.1 e).2 ⟨b,j,u,m⟩
      omega
    unfold Account.cost at u
    have := q.1 (by omega)
    have := (p.2.1 e).1
    omega
  by_cases g : 5 ≤ b.l
  · unfold right left
    by_cases u : a.cost ≤ 1
    · have := (q.2.1 g).2 ⟨a,i,u,m⟩
      omega
    unfold Account.cost at u
    have := p.1 (by omega)
    have := (q.2.1 g).1
    omega
  exact indirect s l unique i j m (by omega) (by omega)
end Overlap.Stars.Passage
