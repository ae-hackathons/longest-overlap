import LengthEight.Rings
open List
namespace Overlap.Eight
variable {a b : Account} {T : List Account} {z : Nat → Nat} {i : Nat} {w : W} {L I : Bag}

def Demand (T : List Account) (i n : Nat) :=
  ∃ b ∈ T, b.word.length = 11 ∧ vertex i <:+: b.word ∧ b.cost = n

def Valid (T : List Account) (z : Nat → Nat) :=
  (∀ i, z i ≤ 2) ∧
  (∀ i a, a ∈ T → a.word.length = 11 → vertex i <:+: a.word → 2 ≤ z i + a.cost) ∧
  (∀ i a, a ∈ T → a.word.length = 15 → vertex i <:+: a.word → z i ≤ a.cost)

theorem allocate (s : T.Pairwise Safe) (c : ∀ a ∈ T, ClosedAt 7 a.word) :
    ∃ z, Valid T z := by
  classical
  let z (i : Nat) := if Demand T i 0 then 2 else if Demand T i 1 then 1 else 0
  refine ⟨z,?_,?_,?_⟩
  · intro i
    unfold z
    split
    · omega
    split <;> omega
  · intro i a p l v
    unfold z
    split
    · omega
    next e =>
      have : a.cost ≠ 0 := fun h => e ⟨a,p,l,v,h⟩
      split
      · omega
      next e' =>
        have : a.cost ≠ 1 := fun h => e' ⟨a,p,l,v,h⟩
        omega
  · intro i a p l v
    have lower : ∀ n, Demand T i n → 2 ≤ n+a.cost := by
      rintro n ⟨b,q,y,w,h⟩
      have ne : a.word ≠ b.word := fun t => by rw [t] at l;omega
      have := incident ⟨c _ p,c _ q,vertex i,rfl,v,w⟩ (safe_of_mem s p q ne)
      omega
    unfold z
    split
    next d => have := lower _ d;omega
    split
    next d => have := lower _ d;omega
    omega

theorem rate_floor (h : ∀ j, z j ≤ 2) (L : Bag) : 36*L.length ≤ bill z L := by
  induction L with
  | nil => simp [bill]
  | cons w L ih =>
    have := h (pick w)
    simp only [bill,map_cons,sum_cons,length_cons] at ih ⊢
    unfold rate at *
    split <;> omega

theorem small_score (c : ClosedAt 7 w) (n : (windows 7 w).Nodup)
    (h : ∀ a ∈ windows 7 w, Allowed a) (p : Nat) (e : w.length = p+7)
    (u : p=4 ∨ p=8) :
    ∃ i, vertex i <:+: w ∧ score z w = p*(if p = 4 then 72+6*z i else 42-3*z i) := by
  have k : w.take 8 ∈ windows 7 w :=
    win_iff.mpr ⟨by simp;omega,(take_prefix ..).isInfix⟩
  obtain ⟨i,m⟩ := h _ k
  have r : Ring p i (w.take 8) := by
    rcases u with rfl|rfl
    · exact four_ring m
    exact eight_ring m
  unfold Ring at r
  rw [← chunk_eq c e (by omega)] at r
  exact ⟨i,(r rfl n).1,(r rfl n).2 z⟩

theorem piece_score (v : Valid T z) (p : a ∈ T)
    (cl : ClosedAt 7 a.word) (l : 7 < a.word.length)
    (n : (windows 7 a.word).Nodup) (h : ∀ u ∈ windows 7 a.word, Allowed u) :
    336 ≤ score z a.word + 24*a.cost := by
  rcases sizes cl l h with e|e|e
  · obtain ⟨i,g,r⟩ := small_score (z:=z) cl n h 4 e (.inl rfl)
    have := v.2.1 i a p e g
    change score z a.word = 4*(72+6*z i) at r
    omega
  · obtain ⟨i,g,r⟩ := small_score (z:=z) cl n h 8 e (.inr rfl)
    have := v.2.2 i a p e g
    change score z a.word = 8*(42-3*z i) at r
    omega
  have m := rate_floor v.1 (windows 7 a.word)
  rw [size] at m
  unfold score
  omega

theorem score_sum (h : ∀ a ∈ T, 336 ≤ score z a.word + 24*a.cost) :
    336*T.length ≤ bill z ((T.map Account.word).flatMap (windows 7)) + 24*total Account.cost T := by
  induction T with
  | nil => simp
  | cons a T ih =>
    have t := ih (fun a m => h a (mem_cons_of_mem _ m))
    have b := h _ (mem_cons_self ..)
    simp only [score,bill,total,length_cons,map_cons,flatMap_cons,map_append,sum_append,sum_cons] at t b ⊢
    omega

theorem bill_perm (z : Nat → Nat) (p : I.Perm L) : bill z I = bill z L := by
  unfold bill
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp;omega
  | trans _ _ f g => exact f.trans g

theorem unrestricted_order (nd : I.Nodup) (size8 : ∀ x ∈ I, x.length = 8)
    (b : Balanced I) (h : ∀ x ∈ I, Allowed x)
    (budget : ∀ z : Nat → Nat, (∀ j, z j ≤ 2) → bill z I ≤ 52*I.length)
    (g : Run I [w]) : 12*w.length ≤ 25*I.length := by
  obtain ⟨L,r,run⟩ := split_any nd size8 g
  obtain ⟨T,e,s,c⟩ := ledger run
  have f : ∀ a ∈ T, a.word ∈ L := fun a m => e ▸ mem_map_of_mem m
  have cl : ∀ a ∈ T, ClosedAt 7 a.word := fun a m => closed_all r b _ (f a m)
  obtain ⟨z,v⟩ := allocate s cl
  have p := r.1.2
  have all : ∀ a ∈ T, 336 ≤ score z a.word + 24*a.cost := by
    intro a m
    have j := f a m
    apply piece_score v m (cl _ m) (r.1.1 _ j)
    · have t := p.nodup_iff.mp nd
      obtain ⟨q,u,d⟩ := mem_iff_append.mp j
      rw [d,flatMap_append,flatMap_cons] at t
      exact (nodup_append.mp (nodup_append.mp t).2.1).1
    · exact fun _ k => h _ (p.mem_iff.mpr (mem_flatMap.mpr ⟨a.word,j,k⟩))
  have t := score_sum all
  rw [e] at t
  have q := budget z v.1
  have same := bill_perm z p
  have ns : T.length = L.length := by rw [←e,length_map]
  have ls := letters_eq e
  unfold letters at ls
  have m := window_sum (L:=L) (fun w mw => Nat.le_of_lt (r.1.1 w mw))
  have u := p.length_eq
  omega
end Overlap.Eight
