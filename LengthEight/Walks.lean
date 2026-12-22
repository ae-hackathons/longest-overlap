import LengthEight.Exceptions
open List
namespace Overlap.Stars.Exchange
variable {I L : Bag} {x y opt g : W} {d : Int} {K k : Nat} {tax offset : W → Nat}

def Link (L : Bag) (x y : W) (k : Nat) :=
  x ∈ L ∧ first x ≠ lastV x ∧ y ∈ L ∧ first y ≠ lastV y ∧
  ∃ v : W, v <:+ x ∧ v <+: y ∧ v.length = k ∧ k ≤ 6

def debit (x y : W) (k : Nat) := 175 + finalPrice x + (if x=y then 0 else high k)

def Routing (L : Bag) (tax offset : W → Nat) :=
  ∀ x y k, Link L x y k →
    initialPrice y + 25*k + offset y ≤ debit x y k + tax x + offset x

theorem route_bound (r : Ready I L) (nd : I.Nodup) (c : Covers I opt)
    (pos : 7 ≤ opt.length) (run : Run L [g]) (p : Budget (L.filter looped) d)
    (h : Routing L tax offset) (u : ∀ w, offset w ≤ K) (lK : K ≤ 103) :
    12*(g.length : Int) + 103 ≤ 25*(opt.length : Int) + d + pay tax L + K := by
  obtain ⟨T,e,s,y,_,a⟩ := traceTokens run
  have l : ∀ b ∈ T, 7 < b.word.length := fun _ m => r.1.1 _ (e ▸ mem_map_of_mem m)
  let S := fun b : Account => start b + offset b.word
  let R := fun b : Account => finish b + tax b.word + offset b.word
  have b : ∀ z ∈ T, S z ≤ 72+K := fun z m => Nat.add_le_add (le_price z (l _ m)).1 (u _)
  have q : Compatible T S R := by
    intro i m ni j n nj v su pr len
    have f : i.word ∈ L := e ▸ mem_map_of_mem m
    have t : j.word ∈ L := e ▸ mem_map_of_mem n
    have z := (open_exit r f).2 _ t v su pr len
    simp [IsOpen,ni] at z
    have w := h i.word j.word v.length ⟨f,ni,t,nj,v,su,pr,rfl,by omega⟩
    have := le_price j (l _ n)
    unfold debit at w
    simp only [S,R,finish]
    by_cases eq : i.word=j.word
    · rw [ite_eq_left eq] at w
      omega
    rw [ite_eq_right eq] at w
    have := cover_cap ((safe_of_mem s m n eq).1 v su pr)
    omega
  obtain ⟨P,_,_,_,j,v⟩ := p (core T) (by rw [←e,filter_map];rfl) (s.filter _)
  classical
  let f : Sign := fun w => decide (P w)
  specialize v f (fun w i => decide_eq_true i) (fun w i => decide_eq_false (fun m => j w m i))
  have capL : 72+K ≤ 175 := by omega
  have t := combine (T:=T) tax f (rise capL b) l (by
    intro i m ne
    have := cell capL b q m ne (l _ m)
    simp only [S,R] at this ⊢
    omega)
  rw [e,net f l a] at t
  have := lower25 (rise capL b) r.1 nd c pos
  unfold letters at t
  omega

/-- Accumulate a signed shortfall backwards along any finite walk.
    Truncation at zero allows restarting at any point. -/
inductive Walk (L : Bag) (tax : W → Nat) : W → Nat → Prop where
  | stop (x : W) : Walk L tax x 0
  | step {x y : W} {k n : Nat} (link : Link L x y k) (rest : Walk L tax y n) :
      Walk L tax x (initialPrice y + 25*k + n - (debit x y k + tax x))

theorem bounded_walks :
    (∀ x n, Walk L tax x n → n ≤ K) ↔
    ∃ offset, Routing L tax offset ∧ ∀ w, offset w ≤ K := by
  constructor
  · intro h
    let F := fun w => Classical.choose (peak (Walk L tax w) K)
    have ok : ∀ w, F w ≤ K ∧ (F w = 0 ∨ Walk L tax w (F w)) ∧
        ∀ n, n ≤ K → Walk L tax w n → n ≤ F w :=
      fun w => Classical.choose_spec (peak (Walk L tax w) K)
    refine ⟨F,?_,fun w => (ok w).1⟩
    intro x y k m
    have j : Walk L tax y (F y) := (ok y).2.1.elim (fun e => e.symm ▸ Walk.stop y) id
    have t := Walk.step m j
    have := (ok x).2.2 _ (h _ _ t) t
    omega
  rintro ⟨f,r,u⟩ x n p
  suffices n ≤ f x from Nat.le_trans this (u x)
  induction p with
  | stop => omega
  | step j _ ih =>
    have := r _ _ _ j
    omega

theorem obstruction (b : Beats I opt g) (r : Ready I L) (run : Run L [g])
    (p : Budget (L.filter looped) d) (lK : K ≤ 103)
    (room : d + (pay tax L : Int) + K ≤ 103) :
    ∃ x n, Walk L tax x n ∧ K < n := by
  by_cases a : ∃ x n, Walk L tax x n ∧ K < n
  · exact a
  have z : ∀ x n, Walk L tax x n → n ≤ K :=
    fun x n t => Nat.le_of_not_gt (fun v => a ⟨x,n,t,v⟩)
  obtain ⟨f,h,u⟩ := bounded_walks.mp z
  obtain ⟨nd,w,c,s,q⟩ := b
  have := route_bound r nd c (long_opt s w c) run p h u lK
  omega
end Overlap.Stars.Exchange
