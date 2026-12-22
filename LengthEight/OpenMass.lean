import LengthEight.SharedFive
open List
namespace Overlap.Stars.Exchange
variable {I L : Bag} {w opt x : W} {F : W → Nat} {T : List Account}

variable {limit : Nat}
def Lift25 (limit : Nat) (F : W → Nat) :=
  (∀ z, F z ≤ limit) ∧ ∀ x : W, x.length = 8 → F (lastV x) ≤ 25+F (first x)
def toll25 (F : W → Nat) (x : W) := 25+F (first x)-F (lastV x)
def mass25 (F : W → Nat) (x : W) := pay (toll25 F) (windows 7 x)

theorem telescope25 (h : Lift25 limit F) (l : 7 ≤ x.length) :
    mass25 F x + F (lastV x) + 175 = 25*x.length + F (first x) := by
  induction x with
  | nil => contradiction
  | cons a x ih =>
    by_cases v : 7 ≤ x.length
    · obtain ⟨e,j,k⟩ := head_edge a v
      have u := h.2 (a::x.take 7) (by simp [v])
      rw [e,j] at u
      have y := ih v
      unfold mass25 pay at y ⊢
      rw [front a v,map_cons,sum_cons,toll25,e,j,k,length_cons];omega
    · have e : (a::x).length = 7 := by simp at l ⊢;omega
      have y : lastV (a::x) = first (a::x) := by
        unfold lastV first
        rw [e,Nat.sub_self,drop_zero,←e,take_length]
      rw [y,mass25,short (Nat.le_of_eq e),e]
      simp [pay,Nat.add_comm]

theorem lower25 (h : Lift25 limit F) (d : Decomp I L) (nd : I.Nodup)
    (c : Covers I opt) (pos : 7 ≤ opt.length) :
    pay (mass25 F) L + 175 ≤ 25*opt.length + limit := by
  have e : I ⊆ windows 7 opt := by
    intro w m
    obtain ⟨_,_,t⟩ := mem_flatMap.mp (d.2.mem_iff.mp m)
    exact win_iff.mpr ⟨(win_iff.mp t).1,c _ m⟩
  have l := pay_sub (f:=toll25 F) nd e
  rw [pay_perm d.2] at l
  have z : pay (toll25 F) (L.flatMap (windows 7)) = pay (mass25 F) L := by
    clear l d
    induction L with
    | nil => rfl
    | cons w L ih => simp [mass25,pay] at ih ⊢;exact ih
  rw [z] at l
  have y := telescope25 h pos
  have := h.1 (first opt)
  unfold mass25 at y;omega

def offered (T : List Account) (S : Account → Nat) (z : W) (k : Nat) :=
  ∃ b ∈ T, first b.word ≠ lastV b.word ∧ ∃ u : W,
    u <:+ z ∧ u <+: b.word ∧ u.length ≤ 7 ∧ k+175 ≤ S b + 25*u.length

noncomputable def value (limit : Nat) (T : List Account) (S : Account → Nat) (z : W) :=
  Classical.choose (peak (offered T S z) limit)
variable {S R : Account → Nat}
theorem spec (limit : Nat) (T : List Account) (S : Account → Nat) (z : W) :
    value limit T S z ≤ limit ∧ (value limit T S z=0 ∨ offered T S z (value limit T S z)) ∧
    ∀ k, k ≤ limit → offered T S z k → k ≤ value limit T S z :=
  Classical.choose_spec (peak (offered T S z) limit)

theorem rise (capLimit : limit ≤ 175) (b : ∀ a ∈ T, S a ≤ limit) : Lift25 limit (value limit T S) := by
  refine ⟨fun z => (spec limit T S z).1,?_⟩
  intro x hx
  obtain ⟨m,e,j⟩ := spec limit T S (lastV x)
  rcases e with e|⟨a,i,g,u,s,p,l,h⟩
  · omega
  have := b _ i
  by_cases z : value limit T S (lastV x) ≤ 25
  · omega
  obtain ⟨v,q,r,t⟩ := shift hx s p (by omega)
  have k := (spec limit T S (first x)).2.2 (value limit T S (lastV x)-25) (by omega)
    ⟨a,i,g,v,q,r,by omega,by omega⟩
  omega

def Compatible (T : List Account) (S R : Account → Nat) :=
  ∀ a ∈ T, first a.word ≠ lastV a.word →
    ∀ b ∈ T, first b.word ≠ lastV b.word →
    ∀ v : W, v <:+ a.word → v <+: b.word → v.length ≤ 7 →
      S b + 25*v.length ≤ 175+R a

theorem cell {a : Account} (capLimit : limit ≤ 175) (b : ∀ a ∈ T, S a ≤ limit) (h : Compatible T S R)
    (e : a ∈ T) (i : first a.word ≠ lastV a.word) (l : 7 < a.word.length) :
    25*a.word.length + S a ≤ mass25 (value limit T S) a.word + 175 + R a := by
  have q := telescope25 (rise capLimit b) (Nat.le_of_lt l)
  have u : (first a.word).length = 7 := by simp [first, Nat.le_of_lt l]
  have v := (spec limit T S (first a.word)).2.2 (S a) (b _ e)
    ⟨a,e,i,first a.word,suffix_refl _,take_prefix ..,by omega,by omega⟩
  obtain ⟨_,f,_⟩ := spec limit T S (lastV a.word)
  rcases f with f|⟨y,m,ne,w,s,p,k,t⟩
  · omega
  have := h a e i y m ne w (s.trans (drop_suffix ..)) p k
  omega
end Overlap.Stars.Exchange
