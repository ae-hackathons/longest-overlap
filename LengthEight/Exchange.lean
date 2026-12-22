import LengthEight.Double
open List
namespace Overlap.Stars.Exchange
variable {T U : List Account} {a b : Account} {v : W}
abbrev Sign := W → Bool

def left (a : Account) := a.word.take a.l
def right (a : Account) := a.word.drop (a.word.length - a.r)
def active (n : Nat) := decide (3 ≤ n ∧ n ≤ 5)
def selectL (a : Account) := if active a.l then some (left a) else none
def selectR (a : Account) := if active a.r then some (right a) else none

theorem token_perm (l : ∀ a ∈ T, 7 < a.word.length) (c : Conserved T) :
    (T.filterMap selectL).Perm (T.filterMap selectR) := by
  apply perm_iff_count.mpr
  intro u
  have counts : ∀ S : List Account, (∀ a ∈ S, 7 < a.word.length) →
      (S.filterMap selectL).count u =
        (if active u.length then total (tokenL u) S else 0) ∧
      (S.filterMap selectR).count u =
        (if active u.length then total (tokenR u) S else 0) := by
    intro S
    induction S with
    | nil => simp [total]
    | cons b S ih =>
      intro e
      have h := e _ (mem_cons_self ..)
      obtain ⟨i,j⟩ := ih (fun _ m => e _ (mem_cons_of_mem _ m))
      constructor
      · by_cases q : active b.l
        · have k : (left b).length = b.l := by simp [active] at q;simp [left];omega
          have e : selectL b = some (left b) := by simp [selectL,q]
          rw [filterMap_cons,e];simp only [count_cons,beq_iff_eq]
          by_cases t : left b = u
          · subst u
            have d : tokenL (left b) b = 1 := ite_eq_left ⟨k.symm,take_prefix ..⟩
            simp [k,q,total,d] at i ⊢
            omega
          have d : tokenL u b = 0 := ite_eq_right (fun g => t (by
            unfold left; rw [g.1];exact (prefix_iff_eq_take.mp g.2).symm))
          simp [t,d,total] at i ⊢
          exact i
        have d : active u.length → tokenL u b = 0 := fun s =>
          by unfold tokenL;exact ite_eq_right (fun g => q (by rw [g.1];exact s))
        have e : selectL b = none := by simp [selectL,q]
        rw [filterMap_cons,e]
        by_cases o : active u.length
        · simp [o,d o,total] at i ⊢;exact i
        simp [o] at i ⊢;exact i
      · by_cases q : active b.r
        · have k : (right b).length = b.r := by simp [active] at q;simp [right];omega
          have e : selectR b = some (right b) := by simp [selectR,q]
          rw [filterMap_cons,e];simp only [count_cons,beq_iff_eq]
          by_cases t : right b = u
          · subst u
            have d : tokenR (right b) b = 1 := ite_eq_left ⟨k.symm,drop_suffix ..⟩
            simp [k,q,total,d] at j ⊢
            omega
          have d : tokenR u b = 0 := ite_eq_right (fun g => t (by
            unfold right; rw [g.1];exact (suffix_iff_eq_drop.mp g.2).symm))
          simp [t,d,total] at j ⊢
          exact j
        have d : active u.length → tokenR u b = 0 := fun s =>
          by unfold tokenR;exact ite_eq_right (fun g => q (by rw [g.1];exact s))
        have e : selectR b = none := by simp [selectR,q]
        rw [filterMap_cons,e]
        by_cases o : active u.length
        · simp [o,d o,total] at j ⊢;exact j
        simp [o] at j ⊢;exact j
  obtain ⟨i,j⟩ := counts T l
  rw [i,j]
  split
  · rename_i h
    simp [active] at h
    exact c u (fun a m => by have := l a m;omega)
  rfl

def price (f : Sign) (v : W) : Int := if f v then 2 else -2
def fee (f : Sign) : Option W → Int
  | none => 0
  | some v => price f v
def weight (f : Sign) (a : Account) : Int :=
  6*(a.cost : Int) + fee f (selectR a) - fee f (selectL a)
def bank (f : Sign) (T : List Account) : Int := (T.map (weight f)).sum

theorem perm_sum {α : Type} {A B : List α} (p : A.Perm B) (w : α → Int) :
    (A.map w).sum = (B.map w).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp;omega
  | trans _ _ ih jh => exact ih.trans jh

theorem net (f : Sign) (l : ∀ a ∈ T, 7 < a.word.length) (c : Conserved T) :
    bank f T = 6*(total Account.cost T : Int) := by
  have id : ∀ S : List Account, bank f S + ((S.filterMap selectL).map (price f)).sum =
      6*(total Account.cost S : Int) + ((S.filterMap selectR).map (price f)).sum := by
    intro S
    induction S with
    | nil => simp [bank,total]
    | cons a S ih =>
      simp only [bank,total,map_cons,sum_cons,filterMap_cons] at ih ⊢
      unfold weight at *
      cases selectL a <;> cases selectR a <;> simp [fee] at ih ⊢ <;> omega
  have := id T
  have := perm_sum (token_perm l c) (price f)
  omega

theorem floor_weight (f : Sign) (a : Account) : 16*(a.cost : Int) ≤ 3*weight f a := by
  unfold weight Account.cost selectR selectL active
  simp only [decide_eq_true_eq]
  split <;> split <;> simp [fee,price]
  all_goals repeat' first | omega | split

def demandsR (T : List Account) (v : W) := ∃ b ∈ T, b.cost < v.length ∧ v <+: b.word
def demandsL (T : List Account) (v : W) := ∃ b ∈ T, b.cost < v.length ∧ v <:+ b.word

theorem incompatible (s : ∀ a ∈ T, ∀ b ∈ U, Safe a b)
    (r : demandsR T v) (l : demandsL U v) : False := by
  obtain ⟨a,i,x,y⟩ := r
  obtain ⟨b,j,z,w⟩ := l
  have := (s _ i _ j).2 v w y
  unfold cap at this
  unfold Account.cost at x z
  omega

def Credit (T : List Account) (d : Int) :=
  ∃ R L : W → Prop, (∀ v, R v → demandsR T v) ∧ (∀ v, L v → demandsL T v) ∧
    (∀ v, R v → L v → False) ∧
    ∀ f : Sign, (∀ v, R v → f v = true) → (∀ v, L v → f v = false) → d ≤ bank f T

variable {d e : Int}
theorem plain (h : ∀ f, d ≤ bank f T) : Credit T d :=
  ⟨fun _ => False,fun _ => False,by simp,by simp,by simp,fun f _ _ => h f⟩

theorem Credit.append (p : Credit T d) (q : Credit U e)
    (s : ∀ a ∈ T, ∀ b ∈ U, Safe a b) : Credit (T++U) (d+e) := by
  obtain ⟨R,L,r,l,h,k⟩ := p
  obtain ⟨X,Y,x,y,j,t⟩ := q
  refine ⟨fun v => R v ∨ X v,fun v => L v ∨ Y v,?_,?_,?_,?_⟩
  · rintro v (u|u)
    · obtain ⟨a,m,z⟩ := r v u
      exact ⟨a,mem_append_left _ m,z⟩
    obtain ⟨a,m,z⟩ := x v u
    exact ⟨a,mem_append_right _ m,z⟩
  · rintro v (u|u)
    · obtain ⟨a,m,z⟩ := l v u
      exact ⟨a,mem_append_left _ m,z⟩
    obtain ⟨a,m,z⟩ := y v u
    exact ⟨a,mem_append_right _ m,z⟩
  · rintro v (a|a) (b|b)
    · exact h v a b
    · exact incompatible s (r v a) (y v b)
    · exact incompatible (fun _ i _ z => (s _ z _ i).symm) (x v a) (l v b)
    exact j v a b
  intro f i o
  specialize k f (fun v a => i v (.inl a)) (fun v a => o v (.inl a))
  specialize t f (fun v a => i v (.inr a)) (fun v a => o v (.inr a))
  simp only [bank,map_append,sum_append] at *
  omega

theorem Credit.perm (p : Credit T d) (q : T.Perm U) : Credit U d := by
  obtain ⟨R,L,r,l,h,k⟩ := p
  refine ⟨R,L,?_,?_,h,?_⟩
  · intro v a
    obtain ⟨b,i,u⟩ := r _ a
    exact ⟨b,q.mem_iff.mp i,u⟩
  · intro v a
    obtain ⟨b,i,u⟩ := l _ a
    exact ⟨b,q.mem_iff.mp i,u⟩
  intro f i j
  unfold bank
  rw [←perm_sum q]
  exact k f i j

theorem Credit.realize (p : Credit T d) (l : ∀ a ∈ T, 7 < a.word.length) (c : Conserved T) :
    d ≤ 6*(total Account.cost T : Int) := by
  classical
  obtain ⟨R,L,_,_,h,k⟩ := p
  rw [←net (fun v => decide (R v)) l c]
  exact k _ (fun v a => decide_eq_true a) (fun v b => decide_eq_false (fun a => h v a b))
end Overlap.Stars.Exchange
