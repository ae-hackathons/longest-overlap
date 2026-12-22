import LengthEight.Private
open List
namespace Overlap.Stars
variable {T U : List Account} {L M I : Bag} {m n : Nat} {g opt : W} {J : List Nat}

def Avoids (L : Bag) (J : List Nat) := ∀ m ∈ J, ∀ w ∈ L, m ∉ w

inductive Mixture : Bag → List Nat → Nat → Prop where
  | basic {L : Bag} {n : Nat} (a : Network L n) : Mixture L [] n
  | five {m : Nat} {h a b : W} (p : PrivateFive m h a b) : Mixture [h,a,b] [m] 0
  | append {L M : Bag} {J K : List Nat} {m n : Nat}
      (p : Mixture L J m) (q : Mixture M K n) (a : Avoids L K) (b : Avoids M J) :
      Mixture (L++M) (J++K) (m+n)
  | reorder {L M : Bag} {J : List Nat} {n : Nat} (p : L.Perm M)
      (a : Mixture L J n) : Mixture M J n

theorem absent_balance (a : ∀ w ∈ T, m ∉ w.word) : BalancedAt m T := by
  intro v k _ _
  have l : total (tokenL v) T = 0 := by
    apply zeros
    intro w e
    exact ite_eq_right (fun t => a _ e (t.2.subset k))
  rw [l]
  symm
  apply zeros
  intro w e
  exact ite_eq_right (fun t => a _ e (t.2.subset k))

theorem mixture_cost (p : Mixture L J n) (nd : Clean 7 L)
    (e : T.map Account.word = L) (s : T.Pairwise Safe) (l : Limited T)
    (c : ∀ m ∈ J, BalancedAt m T) : Paid T n := by
  induction p generalizing T with
  | basic a => exact network_cost a nd e s l
  | five t =>
    match T with
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at e
    | [x,y,z] =>
      simp only [map_cons,map_nil,cons.injEq] at e
      obtain ⟨rfl,rfl,rfl,_⟩ := e
      exact private_paid t s (c _ (mem_cons_self ..))
  | append _ _ x y i j =>
    obtain ⟨A,B,rfl,g,f⟩ := split_words e
    unfold Clean at nd
    rw [flatMap_append,nodup_append] at nd
    obtain ⟨a,b,_⟩ := pairwise_append.mp s
    obtain ⟨u,v⟩ := limited_append l
    refine Paid.append (i nd.1 g a u ?_) (j nd.2.1 f b v ?_)
    · intro m h w t d k
      have eq := c _ (mem_append_left _ h) w t d k
      have z := absent_balance (T:=B) (m:=m)
        (fun b q => y _ h _ (f ▸ mem_map_of_mem q)) w t d k
      simp only [total,map_append,sum_append] at eq z ⊢
      omega
    · intro m h w t d k
      have eq := c _ (mem_append_right _ h) w t d k
      have z := absent_balance (T:=A) (m:=m)
        (fun a q => x _ h _ (g ▸ mem_map_of_mem q)) w t d k
      simp only [total,map_append,sum_append] at eq z ⊢
      omega
  | reorder p _ ih =>
    obtain ⟨A,f,q⟩ := perm_lift (T:=T) (p.trans (by rw [e]))
    have k := (p.flatMap_right (windows 7)).nodup_iff.mpr nd
    refine Paid.perm (ih k f ((q.pairwise_iff Safe.symm).mpr s) (limited_perm l q.symm) ?_) q
    intro m b v i j r
    rw [total_perm _ q,total_perm _ q]
    exact c _ b v i j r

theorem mixture_bound (p : Mixture L J n) (d : Decomp I L) (nd : I.Nodup)
    (c : Covers I opt) (pos : 7 ≤ opt.length) (run : Run L [g]) :
    12*g.length + 175 ≤ 25*opt.length + n := by
  obtain ⟨T,e,u,y,lim,bal⟩ := traceTokens run
  have b := mixture_cost p (d.2.nodup_iff.mp nd) e u lim (by
    intro m _ v _ _ k
    apply bal
    intro a z
    have := d.1 a.word (e ▸ mem_map_of_mem z)
    omega)
  have z := letters_eq e
  have v := shortfall d nd c
  have l : T.length = L.length := by rw [←e,length_map]
  unfold Paid at b
  unfold letters at b z
  omega

def MixedInputs (I : Bag) := ∀ L, Ready I L →
  (¬ TinyOpen I ∧ Classified (L.filter looped)) ∨
  (∃ n, Network L n ∧ (n ≤ 175 ∨ ∃ F C, Respects I F ∧ Present I F C ∧ n ≤ 25*levels C 7)) ∨
  (∃ J n, Mixture L J n ∧ n ≤ 175)

theorem mixed_exact : Exact8 MixedInputs 25 12 := by
  apply Eight.sharp_class
  · intro r _ L d
    have p := palette_structured (Eight.family_clean r) (Eight.input_mem r)
    exact .inl ⟨p.1,p.2 L d⟩
  intro I opt g nd u s c run
  obtain ⟨L,r,t⟩ := split_any nd u run
  have z := long_opt run u c
  rcases s L r with ⟨no,b⟩|⟨n,f,m⟩|⟨J,n,p,h⟩
  · have := combined r t nd c z (automatic r nd no) b.funded
    omega
  · rcases m with m|⟨F,C,x,y,h⟩
    · have := network_bound f r.1 nd c z t
      omega
    have := network_levels nd r.1 t c x y f
    omega
  have := mixture_bound p r.1 nd c z t
  omega
end Overlap.Stars
