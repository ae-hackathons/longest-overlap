import LengthEight.Dual
open List
namespace Overlap

def looped (w : W) : Bool := decide (first w = lastV w)
def core (T : List Account) := T.filter (looped ∘ Account.word)
def Funded (L : Bag) := ∀ T : List Account, T.map Account.word = L → T.Pairwise Safe →
    12*letters T + 175*T.length ≤ 25*letters T + 6*total Account.cost T

variable {T : List Account} {L M I : Bag} {F G j : W → Nat} {g opt : W}
theorem via_pairs (p : L.Perm M) (q : Grouped M) : Funded L := by
  intro T e s
  obtain ⟨U,f,b⟩ := perm_lift (T:=T) (p.symm.trans (by rw [e]))
  have u := budget q f ((b.pairwise_iff Safe.symm).mpr s)
  unfold letters at u ⊢
  rw [total_perm _ b,total_perm _ b,b.length_eq] at u
  exact u

theorem via_six (p : Six L) : Funded L := by
  intro T e s
  have u := located e s p
  have v := capacity (T:=T) (fun a m => (p a.word (e ▸ mem_map_of_mem m)).1)
  omega

open Eight in
theorem via_palette (r : Ready I L) (nd : I.Nodup) (hP : Palette I) : Funded L := by
  obtain ⟨b,h,budget⟩ := hP
  intro T e s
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
  unfold letters at ls ⊢
  have m := window_sum (L:=L) (fun w mw => Nat.le_of_lt (r.1.1 w mw))
  have u := p.length_eq
  omega

def Light (L : Bag) (j : W → Nat) :=
  (∀ w ∈ L, Border w (j w)) ∧
  (∀ w ∈ L, first w ≠ lastV w → 35 + 4*j w ≤ 13*(w.length-7))

def Hybrid (I : Bag) :=
  ∀ L, Ready I L → Funded (L.filter looped) ∧ ∃ j, Light L j

set_option maxHeartbeats 1000000 in
theorem distribute (hf : Lift F 7) (hg : Lift G 7)
    (l : ∀ a ∈ T, 7 < a.word.length)
    (v : ∀ a ∈ T, first a.word ≠ lastV a.word → 35 + 4*j a.word ≤ 13*(a.word.length-7))
    (p : ∀ a ∈ T, a.word.length ≤ mass F a.word + j a.word + discount 0 a + debit 0 a)
    (q : ∀ a ∈ T, a.word.length ≤ mass G a.word + j a.word + discount 1 a + debit 1 a) :
    12*letters T + 175*T.length + 4*((T.map Account.word).flatMap (windows 7)).length +
        (25*letters (core T) + 6*total Account.cost (core T)) ≤
    25*letters T + 6*total Account.cost T + 21*pay IsOpen (T.map Account.word) +
        2*pay (mass F) (T.map Account.word) + 2*pay (mass G) (T.map Account.word) +
        (12*letters (core T) + 175*(core T).length) := by
  induction T with
  | nil => simp [letters,core,pay,total]
  | cons a T ih =>
    have t := ih (fun _ m => l _ (mem_cons_of_mem _ m)) (fun _ m => v _ (mem_cons_of_mem _ m))
      (fun _ m => p _ (mem_cons_of_mem _ m)) (fun _ m => q _ (mem_cons_of_mem _ m))
    have e := l _ (mem_cons_self ..)
    simp only [core,letters,pay,total,map_cons,sum_cons,length_cons,flatMap_cons,length_append,size] at t ⊢
    by_cases u : first a.word = lastV a.word
    · have x := telescope hf (Nat.le_of_lt e)
      have y := telescope hg (Nat.le_of_lt e)
      rw [u] at x y
      simp only [filter_cons_of_pos (show (looped ∘ Account.word) a = true by simp [looped,u]),
        map_cons,sum_cons,length_cons,IsOpen,u,ite_true]
      omega
    have x := p _ (mem_cons_self ..)
    have y := q _ (mem_cons_self ..)
    have z := v _ (mem_cons_self ..) u
    have b := arithmetic a
    simp only [filter_cons_of_neg (show ¬ (looped ∘ Account.word) a = true by simp [looped,u]),
        IsOpen,u,ite_false]
    omega

theorem combined (r : Ready I L) (run : Run L [g]) (nd : I.Nodup)
    (c : Covers I opt) (pos : 7 ≤ opt.length) (v : Light L j) (b : Funded (L.filter looped)) :
    12*g.length + 126 ≤ 25*opt.length := by
  obtain ⟨T,e,s,y⟩ := ledger run
  obtain ⟨F,hf,p⟩ := one_price s e r.1.1 v.1 0 (by decide)
  obtain ⟨G,hg,q⟩ := one_price s e r.1.1 v.1 1 (by decide)
  have mem : ∀ a ∈ T, a.word ∈ L := fun _ m => e ▸ mem_map_of_mem m
  have u := distribute hf hg (fun _ m => r.1.1 _ (mem _ m)) (fun _ m => v.2 _ (mem _ m)) p q
  rw [e,←r.1.2.length_eq] at u
  have k := b (core T) (by rw [←e,filter_map];rfl) (s.filter _)
  have uniform : ∀ w ∈ I, w.length = 8 := by
    intro w hw
    obtain ⟨_,_,a⟩ := mem_flatMap.mp (r.1.2.mem_iff.mp hw)
    exact (win_iff.mp a).1
  have f := lower_mass hf nd uniform c pos
  have t := lower_mass hg nd uniform c pos
  rw [pay_windows r.1] at f t
  have a := open_count r nd c pos
  have m := letters_eq e
  have d := window_sum (L:=L) (fun _ mw => Nat.le_of_lt (r.1.1 _ mw))
  rw [←r.1.2.length_eq] at d
  have x : T.length = L.length := by rw [←e,length_map]
  unfold letters at u m k
  omega

theorem long_opt (run : Run I [g]) (u : ∀ w ∈ I, w.length = 8) (c : Covers I opt) :
    7 ≤ opt.length := by
  cases I with
  | nil =>
    have count : ∀ X Y, Run X Y → X = [] → Y = [] := by
      intro X Y t
      induction t with
      | reorder p => intro e;rw [e] at p;exact p.symm.eq_nil
      | trans _ _ i j => exact fun e => j (i e)
      | join => intro h;contradiction
    have := count _ _ run rfl
    contradiction
  | cons w T =>
    have := (c _ (mem_cons_self ..)).length_le
    have := u w (mem_cons_self ..)
    omega

theorem hybrid_exact : Exact8 Hybrid 25 12 := by
  apply Eight.sharp_class
  · intro r _ L ready
    have b := Eight.input_mem r
    have e : ∀ w ∈ L, first w = lastV w := by
      intro w m
      obtain ⟨z,l,p,s⟩ := closed_all ready b.1 _ m
      rw [prefix_iff_eq_take] at p
      rw [suffix_iff_eq_drop] at s
      rw [l] at p s
      exact p.symm.trans s
    have k : L.filter looped = L := filter_eq_self.mpr (fun _ m => decide_eq_true (e _ m))
    rw [k]
    exact ⟨via_palette ready (Eight.family_clean r) b,
      fun _ => 7,fun _ _ _ _ _ h => h,fun _ m n => (n (e _ m)).elim⟩
  intro I opt g nd u h c run
  obtain ⟨L,r,t⟩ := split_any nd u run
  obtain ⟨b,j,v⟩ := h L r
  have := combined r t nd c (long_opt run u c) v b
  omega
end Overlap
