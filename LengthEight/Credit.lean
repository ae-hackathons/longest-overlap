import Overlap
open List
namespace Overlap

/-- A word, with the savings later assigned to its left and right ends. -/
structure Account where
  word : W
  l : Nat
  r : Nat

def Account.cost (a : Account) := a.l+a.r
def cap (a b : Account) := max a.r (max b.l (min a.l b.r))
def Safe (a b : Account) := Bound (cap a b) a.word b.word ∧ Bound (cap b a) b.word a.word

variable {x y v w : W} {a b c : Account} {L R : Bag} {T U : List Account}

theorem Safe.symm (h : Safe a b) : Safe b a := ⟨h.2,h.1⟩
theorem caps (a b : Account) : cap a b + cap b a ≤ a.cost + b.cost := by
  unfold cap Account.cost
  omega

theorem children {l r : Nat} (h : Safe ⟨x++v++y,l,r⟩ c)
    (f : Both v.length (x++v) c.word) (g : Both v.length (v++y) c.word) :
    Safe ⟨x++v,l,v.length⟩ c ∧ Safe ⟨v++y,v.length,r⟩ c := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro z s p
    exact Nat.le_trans (f.1 _ s p) (Nat.le_max_left _ _)
  · intro z s p
    have i := h.2 _ s (p.trans (prefix_append _ _))
    have j := f.2 _ s p
    simp only [cap] at i ⊢
    omega
  · intro z s p
    have m : v++y <:+ x++v++y := by rw [append_assoc];exact suffix_append _ _
    have i := h.1 _ (s.trans m) p
    have j := g.1 _ s p
    simp only [cap] at i ⊢
    omega
  · intro z s p
    have i := g.2 _ s p
    simp only [cap]
    omega

theorem perm_lift (h : L.Perm (T.map Account.word)) :
    ∃ U : List Account, U.map Account.word = L ∧ U.Perm T := by
  induction L generalizing T with
  | nil =>
    have := h.symm.eq_nil
    simp at this
    exact ⟨[],rfl,by simp [this]⟩
  | cons w L ih =>
    obtain ⟨a,m,rfl⟩ := mem_map.mp (h.mem_iff.mp (mem_cons_self ..))
    obtain ⟨u,v,rfl⟩ := mem_iff_append.mp m
    have p : (u ++ a::v).Perm (a::(u++v)) := perm_middle
    obtain ⟨U,e,q⟩ := ih (T:=u++v) (h.trans (p.map Account.word)).cons_inv
    exact ⟨a::U,by simp [e],(q.cons _).trans p.symm⟩

def total (f : Account → Nat) (T : List Account) := (T.map f).sum
theorem total_perm (f : Account → Nat) (h : U.Perm T) : total f U = total f T := by
  unfold total
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp;omega
  | trans _ _ ih jh => exact ih.trans jh

def Ledger (L : Bag) (n : Nat) := ∃ T : List Account,
  T.map Account.word = L ∧ T.Pairwise Safe ∧
  2 * total (fun a => a.word.length) T = 2*n + total Account.cost T

theorem rewind {n : Nat} (run : Run L R) (h : Ledger R n) : Ledger L n := by
  induction run with
  | trans _ _ i j => exact i (j h)
  | reorder p =>
    obtain ⟨T,e,pw,t⟩ := h
    obtain ⟨U,f,q⟩ := perm_lift (T:=T) (p.trans (by rw [e]))
    exact ⟨U,f,(q.pairwise_iff Safe.symm).mpr pw,by rw [total_perm _ q,total_perm _ q];exact t⟩
  | join x v y L m =>
    obtain ⟨T,e,pw,t⟩ := h
    cases T with
    | nil => contradiction
    | cons a T =>
      obtain ⟨w,l,r⟩ := a
      obtain ⟨e₁,e₂⟩ := cons.inj e
      change w = _ at e₁
      subst w
      subst L
      obtain ⟨u,g⟩ := pairwise_cons.mp pw
      obtain ⟨j,k⟩ := pairwise_cons.mp m
      obtain ⟨k,_⟩ := pairwise_cons.mp k
      have both := j _ (mem_cons_self ..)
      have aux := fun c (hc : c ∈ T) => children (u c hc)
        (j _ (mem_cons_of_mem _ (mem_map_of_mem hc))) (k _ (mem_map_of_mem hc))
      refine ⟨⟨x++v,l,v.length⟩ :: ⟨v++y,v.length,r⟩ :: T,rfl,
        pairwise_cons.mpr ⟨?_,pairwise_cons.mpr ⟨fun c hc => (aux c hc).2,g⟩⟩,?_⟩
      · intro c hc
        rcases mem_cons.mp hc with rfl|hc
        · constructor
          · intro z s p
            have := both.1 z s p
            simp only [cap];omega
          · intro z s p
            have := both.2 z s p
            simp only [cap];omega
        exact (aux c hc).1
      · simp only [total,map_cons,sum_cons,Account.cost,length_append] at t ⊢
        omega

theorem ledger (h : Run L [w]) : Ledger L w.length := by
  apply rewind h
  exact ⟨[⟨w,0,0⟩],rfl,by simp,by simp [total,Account.cost]⟩
end Overlap
