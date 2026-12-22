import LengthEight.OpenPrice
open List
namespace Overlap.Stars.Exchange
variable {I L M : Bag} {T U : List Account} {opt g : W} {F : W → Nat}
    {d : Int}
set_option maxHeartbeats 800000

theorem combine (extra : W → Nat) (f : Sign) {limit : Nat} (b : Lift25 limit F)
    (l : ∀ a ∈ T, 7 < a.word.length)
    (t : ∀ a ∈ T, first a.word ≠ lastV a.word →
      25*a.word.length + start a ≤ mass25 F a.word + 175 + finish a + extra a.word) :
    12*(letters T : Int) + bank f (core T) ≤
      (pay (mass25 F) (T.map Account.word) : Int) + bank f T + need (core T) + pay extra (T.map Account.word) := by
  induction T with
  | nil => simp [letters,bank,core,need,pay,total]
  | cons a T ih =>
    have k := ih (fun _ m => l _ (mem_cons_of_mem _ m)) (fun _ m => t _ (mem_cons_of_mem _ m))
    have i := l _ (mem_cons_self ..)
    by_cases e : first a.word = lastV a.word
    · have z := telescope25 b (Nat.le_of_lt i)
      rw [e] at z
      have h : (looped ∘ Account.word) a = true := by simp [looped,e]
      simp only [core,filter_cons_of_pos h,need,letters,bank,pay,total,length_cons,map_cons,sum_cons] at k ⊢
      omega
    have h : ¬(looped ∘ Account.word) a = true := by simp [looped,e]
    have v := t _ (mem_cons_self ..) e
    have := price_cost a f
    have := adequate i
    simp only [core,filter_cons_of_neg h,need,letters,bank,pay,total,map_cons,sum_cons] at k ⊢
    omega

theorem adjusted_bound {extra : W → Nat} (r : Decomp I L) (nd : I.Nodup) (c : Covers I opt)
    (pos : 7 ≤ opt.length) (run : Run L [g])
    (test : Adjusted L extra) (p : Budget (L.filter looped) d) :
    12*(g.length : Int) + 103 ≤ 25*(opt.length : Int) + d + pay extra L := by
  obtain ⟨T,e,s,y,_,a⟩ := traceTokens run
  have l : ∀ b ∈ T, 7 < b.word.length := fun _ m => r.1 _ (e ▸ mem_map_of_mem m)
  have b : ∀ a ∈ T, start a ≤ 72 := fun a m => (le_price a (l a m)).1
  have q := compatible test e r.1 s
  have k := p (core T) (by rw [←e,filter_map];rfl) (s.filter _)
  obtain ⟨R,_,_,_,h,u⟩ := k
  classical
  let f : Sign := fun v => decide (R v)
  specialize u f (fun v i => decide_eq_true i) (fun v i => decide_eq_false (fun j => h v j i))
  have j := combine (T:=T) extra f (rise (by decide : 72 ≤ 175) b) l (fun _ m t => by simpa only [Nat.add_assoc] using cell (by decide : 72 ≤ 175) b q m t (l _ m))
  rw [e,net f l a] at j
  have := lower25 (rise (by decide : 72 ≤ 175) b) r nd c pos
  unfold letters at j
  omega

theorem open_bound (r : Decomp I L) (nd : I.Nodup) (c : Covers I opt)
    (pos : 7 ≤ opt.length) (run : Run L [g])
    (test : OpenTest L) (p : Budget (L.filter looped) d) :
    12*(g.length : Int) + 103 ≤ 25*(opt.length : Int) + d := by
  have z := adjusted_bound (extra:=fun _ => 0) r nd c pos run test p
  simpa [flat_charge] using z

theorem no_closed (p : ∀ x ∈ L, first x ≠ lastV x) : Budget (L.filter looped) 0 := by
  have e : L.filter looped = [] := by
    apply eq_nil_iff_forall_not_mem.mpr
    intro x m
    have i := mem_filter.mp m
    exact p _ i.1 (of_decide_eq_true i.2)
  rw [e]
  apply raw
  intro T h
  simp at h
  simp [need,letters,total,h]

theorem open_only (r : Decomp I L) (nd : I.Nodup) (c : Covers I opt)
    (pos : 7 ≤ opt.length) (run : Run L [g])
    (test : OpenTest L) (p : ∀ x ∈ L, first x ≠ lastV x) :
    12*g.length + 103 ≤ 25*opt.length := by
  have := open_bound r nd c pos run test (no_closed p)
  omega
end Overlap.Stars.Exchange
