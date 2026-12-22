import LengthEight.Uniform
open List
namespace Overlap.Stars

def exposedL (v : W) (a : Account) :=
  if a.l < v.length ∧ v <+: a.word then 1 else 0
def exposedR (v : W) (a : Account) :=
  if a.r < v.length ∧ v <:+ a.word then 1 else 0

def Limited (T : List Account) := ∀ v : W,
  total (exposedL v) T ≤ 1 ∨ total (exposedR v) T = 0

variable {x y v w : W} {L R : Bag} {T : List Account}

theorem zeros {f : Account → Nat} (h : ∀ a ∈ T, f a = 0) : total f T = 0 := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    have g := ih (fun b m => h b (mem_cons_of_mem _ m))
    simp only [total,map_cons,sum_cons,h a (mem_cons_self ..),Nat.zero_add]
    exact g

theorem limited_small {n : Nat} (d : n < v.length)
    (h : MaxAt n (T.map Account.word)) :
    total (exposedL v) T ≤ 1 ∨ total (exposedR v) T = 0 := by
  induction T with
  | nil => exact .inr rfl
  | cons a T ih =>
    obtain ⟨k,t⟩ := pairwise_cons.mp h
    specialize ih t
    by_cases e : a.r < v.length ∧ v <:+ a.word
    · have z : total (exposedL v) T = 0 := by
        apply zeros
        intro b m
        exact ite_eq_right (fun u => Nat.not_le.mpr d ((k _ (mem_map_of_mem m)).1 v e.2 u.2))
      left
      change exposedL v a + total _ T ≤ 1
      rw [z]
      unfold exposedL
      split <;> omega
    have er : exposedR v a = 0 := ite_eq_right e
    by_cases f : a.l < v.length ∧ v <+: a.word
    · right
      apply zeros
      intro b m
      rcases mem_cons.mp m with rfl|m
      · exact er
      exact ite_eq_right (fun u => Nat.not_le.mpr d ((k _ (mem_map_of_mem m)).2 v u.2 f.2))
    have el : exposedL v a = 0 := ite_eq_right f
    simpa only [total,map_cons,sum_cons,el,er,Nat.zero_add] using
      (show exposedL v a + total (exposedL v) T ≤ 1 ∨
          exposedR v a + total (exposedR v) T = 0 by rw [el,er,Nat.zero_add,Nat.zero_add];exact ih)

def tokenL (v : W) (a : Account) :=
  if a.l = v.length ∧ v <+: a.word then 1 else 0
def tokenR (v : W) (a : Account) :=
  if a.r = v.length ∧ v <:+ a.word then 1 else 0

def Conserved (T : List Account) := ∀ v : W, (∀ a ∈ T, v.length ≤ a.word.length) →
    total (tokenL v) T = total (tokenR v) T

theorem conserve_split {l r : Nat} (h : Conserved (⟨x++v++y,l,r⟩::T)) :
    Conserved (⟨x++v,l,v.length⟩::⟨v++y,v.length,r⟩::T) := by
  intro u m
  simp only [forall_mem_cons] at m
  have a := m.1
  have b := m.2.1
  specialize h u (forall_mem_cons.mpr ⟨by simp only [length_append] at a ⊢;omega,m.2.2⟩)
  have p : u <+: x++v++y ↔ u <+: x++v := by
    rw [prefix_iff_eq_take,prefix_iff_eq_take,take_append_of_le_length a]
  have q : u <:+ x++v++y ↔ u <:+ v++y := by
    rw [append_assoc,suffix_iff_eq_drop,suffix_iff_eq_drop,length_append,
      show x.length+(v++y).length-u.length = x.length+((v++y).length-u.length) by omega,
      ←drop_drop,drop_left]
  have e : (v.length = u.length ∧ u <+: v++y) ↔ (v.length = u.length ∧ u <:+ x++v) := by
    by_cases l : v.length = u.length
    · rw [prefix_iff_eq_take,suffix_iff_eq_drop,←l,take_left,length_append,
        Nat.add_sub_cancel,drop_left]
    simp [l]
  simp only [total,map_cons,sum_cons,tokenL,tokenR,p,q,e] at h ⊢
  omega

def Tracked (L : Bag) (n : Nat) := ∃ T : List Account,
  T.map Account.word = L ∧ T.Pairwise Safe ∧
  2 * total (fun a => a.word.length) T = 2*n + total Account.cost T ∧ Limited T

def FullTrace (L : Bag) (n : Nat) := ∃ T : List Account,
  T.map Account.word = L ∧ T.Pairwise Safe ∧
  2 * total (fun a => a.word.length) T = 2*n + total Account.cost T ∧ Limited T ∧ Conserved T

theorem traceBack {n : Nat} (run : Run L R) (h : FullTrace R n) : FullTrace L n := by
  induction run with
  | trans _ _ i j => exact i (j h)
  | reorder p =>
    obtain ⟨T,e,pw,t,z,cns⟩ := h
    obtain ⟨U,f,q⟩ := perm_lift (T:=T) (p.trans (by rw [e]))
    exact ⟨U,f,(q.pairwise_iff Safe.symm).mpr pw,by rw [total_perm _ q,total_perm _ q];exact t,by intro v;rw [total_perm _ q,total_perm _ q];exact z v,
      by
        intro v m
        rw [total_perm _ q,total_perm _ q]
        exact cns v (fun a i => m _ (q.mem_iff.mpr i))⟩
  | join x v y L m =>
    obtain ⟨T,e,pw,t,z,cns⟩ := h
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
        pairwise_cons.mpr ⟨?_,pairwise_cons.mpr ⟨fun c hc => (aux c hc).2,g⟩⟩,?_,?_,conserve_split cns⟩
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

      · intro u
        by_cases d : v.length < u.length
        · exact limited_small d m
        specialize z u
        have f := show x++v <+: x++v++y from prefix_append _ _
        have g' : v++y <:+ x++v++y := by rw [append_assoc];exact suffix_append _ _
        have le : exposedL u ⟨x++v,l,v.length⟩ ≤ exposedL u ⟨x++v++y,l,r⟩ := by
          simp only [exposedL]
          split
          · rename_i h
            rw [ite_eq_left ⟨h.1,h.2.trans f⟩]; omega
          omega
        have re : exposedR u ⟨v++y,v.length,r⟩ ≤ exposedR u ⟨x++v++y,l,r⟩ := by
          simp only [exposedR]
          split
          · rename_i h
            rw [ite_eq_left ⟨h.1,h.2.trans g'⟩]; omega
          omega
        have e₁ : exposedL u ⟨v++y,v.length,r⟩ = 0 := ite_eq_right (fun a => d a.1)
        have e₂ : exposedR u ⟨x++v,l,v.length⟩ = 0 := ite_eq_right (fun a => d a.1)
        simp only [total,map_cons,sum_cons,e₁,e₂] at z ⊢
        omega

theorem traceTokens (h : Run L [w]) : FullTrace L w.length := by
  apply traceBack h
  exact ⟨[⟨w,0,0⟩],rfl,by simp,by simp [total,Account.cost],by intro v;left;simp [total,exposedL];split <;> simp,
    by
      intro v _
      cases v <;> simp [total,tokenL,tokenR]⟩

theorem traceEnds (h : Run L [w]) : Tracked L w.length := by
  obtain ⟨T,a,b,c,d,_⟩ := traceTokens h
  exact ⟨T,a,b,c,d⟩
end Overlap.Stars

