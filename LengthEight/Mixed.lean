import LengthEight.Decision
import LengthEight.StarTable
open List
namespace Overlap.Stars.Mixed
variable {h g opt : W} {p i k : Nat} {T : List Account} {L I : Bag}

def inside (p s i : Nat) : Bool := decide (slide p s i < s+8)
noncomputable def view (h : W) (p s : Nat) (T : List Account) :=
  T.filter (fun a => inside p s (site h a))

def hits (p i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => hits p i k + if inside p k i then 1 else 0

theorem prefix_hits (ip : i < p) (pk : k ≤ p) (l : 8 ≤ p) :
    hits p i k = min k (i+1) - min k (i-7) + (k-(p+i-7)) := by
  induction k with
  | zero => simp [hits]
  | succ k ih =>
    rw [hits,ih (by omega)]
    split
    · next u =>
        simp [inside,slide] at u
        split at u <;> simp at u <;> omega
    · next u =>
        simp [inside,slide] at u
        split at u <;> simp at u <;> omega

theorem eight_hits (ip : i < p) (l : 8 ≤ p) : hits p i p = 8 := by
  rw [prefix_hits ip (by omega) l];omega

noncomputable def tally (h : W) (p : Nat) (f : Account → Nat) (T : List Account) : Nat → Nat
  | 0 => 0
  | k+1 => tally h p f T k + total f (view h p k T)

theorem tally_cons (f : Account → Nat) (a : Account) :
    tally h p f (a::T) k = hits p (site h a) k * f a + tally h p f T k := by
  induction k with
  | zero => simp [tally,hits]
  | succ k ih =>
    rw [tally,tally,ih,hits,Nat.add_mul]
    unfold view
    rw [filter_cons]
    split <;> simp [total] <;> omega

theorem count_all (f : Account → Nat) (ok : ∀ a ∈ T, site h a < p) (l : 8 ≤ p) :
    tally h p f T p = 8 * total f T := by
  induction T with
  | nil =>
    suffices ∀ j, tally h p f [] j = 0 by simp [this,total]
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp [tally,ih,total,view]
  | cons a T ih =>
    rw [tally_cons,eight_hits (ok a (mem_cons_self ..)) l,
      ih (fun a m => ok a (mem_cons_of_mem _ m))]
    simp [total];omega


/-- One table row for each consecutive block of eight sites. -/
def Receipts (h : W) (p : Nat) (T : List Account) :=
  ∃ F : Nat → Nat, F p = F 0 ∧ ∀ s < p, ∃ r ∈ table.flatten,
    r.src = F s ∧ r.dst = F (s+1) ∧ Paid (view h p s T) r.cap

theorem priced (l : 8 ≤ p) (ok : ∀ a ∈ T, site h a < p)
    (r : Receipts h p T) : Paid T (13*p - (2*p)/9) := by
  obtain ⟨F,eq,rows⟩ := r
  have u : ∀ k, k ≤ p → 1575*tally h p (fun _ => 1) T k + F 0 ≤
      117*tally h p (fun a => a.word.length) T k +
      54*tally h p Account.cost T k + 920*k + F k := by
    intro k
    induction k with
    | zero => simp [tally]
    | succ k ih =>
      intro m
      have z := ih (by omega)
      obtain ⟨row,hr,i,j,v⟩ := rows k m
      have b := entry_ok hr
      unfold Paid letters at v
      rw [tally,tally,tally,units]
      omega
  have v := u p (by omega)
  rw [count_all _ ok l,count_all _ ok l,count_all _ ok l,units] at v
  rw [eq] at v
  unfold Paid letters
  omega


/-- The external enumeration has precisely this remaining obligation.
    No output ratio, greedy run or optimal cover occurs here. -/
def LocalCoverage := ∀ (h : W) (T : List Account),
  15 ≤ h.length → Attachments h (T.map Account.word) →
  Clean 7 (h :: T.map Account.word) → T.Pairwise Safe → Receipts h (h.length-7) T

theorem from_receipts (e : Attachments h L) (l : 15 ≤ h.length)
    (eq : T.map Account.word = h::L)
    (rows : Receipts h (h.length-7) T.tail) : Paid T (84 - 2*(h.length-7)/9) := by
  cases T with
  | nil => contradiction
  | cons a T =>
    obtain ⟨rfl,rfl⟩ := cons.inj eq
    have ok : ∀ b ∈ T, site a.word b < a.word.length-7 := by
      intro b m
      have j := (position (e.2.2 _ (mem_map_of_mem m)).2.2 (by omega)).2
      unfold site;omega
    have z := priced (by omega) ok (show Receipts a.word _ T from rows)
    simp only [Paid,letters,total,map_cons,sum_cons,length_cons] at z ⊢
    omega

theorem mixed_cost (check : LocalCoverage) (e : Attachments h L) (l : 15 ≤ h.length)
    (nd : Clean 7 (h::L)) (u : T.Pairwise Safe) (eq : T.map Account.word = h::L) :
    Paid T (84 - 2*(h.length-7)/9) := by
  apply from_receipts e l eq
  cases T with
  | nil => contradiction
  | cons a T =>
    obtain ⟨rfl,rfl⟩ := cons.inj eq
    exact check _ _ l e nd (pairwise_cons.mp u).2

theorem two_mixed (check : LocalCoverage) {w : W} {M : Bag}
    (a : Attachments h L) (b : Attachments w M)
    (x : 15 ≤ h.length) (y : 15 ≤ w.length)
    (nd : Clean 7 ((h::L)++(w::M))) (c : Covers (((h::L)++(w::M)).flatMap (windows 7)) opt)
    (run : Run ((h::L)++(w::M)) [g]) : 12*g.length + 7 ≤ 25*opt.length := by
  obtain ⟨T,eq,s,z⟩ := ledger run
  obtain ⟨A,B,rfl,f,j⟩ := split_words eq
  have n := nd
  unfold Clean at n
  rw [flatMap_append,nodup_append] at n
  obtain ⟨u,v,_⟩ := pairwise_append.mp s
  have cost := (mixed_cost check a x n.1 u f).append (mixed_cost check b y n.2.1 v j)
  have k := letters_eq eq
  have l := congrArg length eq
  rw [length_map] at l
  have long : ∀ t ∈ (h::L)++(w::M), 7 < t.length := by
    intro t m
    exact (mem_append.mp m).elim (a.long _) (b.long _)
  have p := shortfall ⟨long,Perm.refl _⟩ nd c
  have m := (c _ (mem_flatMap.mpr ⟨h,by simp,(win_ne (a.long _ (mem_cons_self ..))).choose_spec⟩)).length_le
  have := (win_iff.mp (win_ne (a.long _ (mem_cons_self ..))).choose_spec).1
  unfold Paid at cost
  unfold letters at cost k
  omega
end Overlap.Stars.Mixed
