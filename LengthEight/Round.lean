import LengthEight.Shared
open List
namespace Overlap.Stars
variable {h x : W} {p i k : Nat} {T : List Account}

def twice (h : W) := h ++ h.drop 7

theorem copy_letter (cl : ClosedAt 7 h) (len : h.length=p+7)
    (_lt : i < h.length) : (twice h)[p+i]? = h[i]? := by
  unfold twice
  by_cases e : i < 7
  · rw [getElem?_append_left (by omega : p+i < h.length),step cl len e]
  rw [getElem?_append_right (by omega : h.length ≤ p+i),getElem?_drop,
    show 7+(p+i-h.length)=i by omega]

def slide (p s i : Nat) := if i < s then p+i else i
def inside (p s i : Nat) : Bool := decide (slide p s i < s+4)
noncomputable def view (h : W) (p s : Nat) (T : List Account) :=
  T.filter (fun a => inside p s (site h a))

theorem moved (cl : ClosedAt 7 h) (len : h.length=p+7)
    (m : Spot h x i) (s : Nat) : Spot (twice h) x (slide p s i) := by
  obtain ⟨lt,j,v,r⟩ := m
  refine ⟨by simp only [twice,length_append,length_drop,slide];split <;> omega,j,v,?_⟩
  intro t ht
  rw [r t ht]
  unfold slide
  split
  · rw [Nat.add_assoc,copy_letter cl len (by omega)]
  unfold twice
  rw [getElem?_append_left (by omega : i+t < h.length)]

theorem local_paid (cl : ClosedAt 7 h) (len : h.length=p+7)
    (r : Region h (site h) 0 p T) (s : Nat) (u : s < p) : Paid (view h p s T) 51 := by
  apply four_slots (h:=twice h) (pos:=fun a => slide p s (site h a)) (s:=s)
  refine ⟨?_,r.2.1.filter _,r.2.2.filter _⟩
  intro a m
  obtain ⟨v,z⟩ := mem_filter.mp m
  obtain ⟨i,j,k,e,_,_⟩ := r.1 a v
  exact ⟨i,j,k,moved cl len e s,by simp only [slide];split <;> omega,of_decide_eq_true z⟩

def hits (p i : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => hits p i k + if inside p k i then 1 else 0

theorem prefix_hits (ip : i < p) (pk : k ≤ p) (l : 4 ≤ p) :
    hits p i k = min k (i+1) - min k (i-3) + (k-(p+i-3)) := by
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

theorem four_hits (ip : i < p) (l : 4 ≤ p) : hits p i p = 4 := by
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

theorem count_all (f : Account → Nat) (ok : ∀ a ∈ T, site h a < p) (l : 4 ≤ p) :
    tally h p f T p = 4 * total f T := by
  induction T with
  | nil =>
    suffices ∀ j, tally h p f [] j = 0 by simp [this,total]
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp [tally,ih,total,view]
  | cons a T ih =>
    rw [tally_cons,four_hits (ok a (mem_cons_self ..)) l,
      ih (fun a m => ok a (mem_cons_of_mem _ m))]
    simp [total];omega

theorem units (T : List Account) : total (fun _ => 1) T = T.length := by
  induction T with
  | nil => rfl
  | cons a T ih => simp [total] at ih ⊢;omega

theorem circular_strong (cl : ClosedAt 7 h) (len : h.length=p+7) (l : 4 ≤ p)
    (r : Region h (site h) 0 p T) : Paid T (13*p-p/4) := by
  have u : ∀ k, k ≤ p → 175*tally h p (fun _ => 1) T k ≤
      13*tally h p (fun a => a.word.length) T k +
      6*tally h p Account.cost T k + 51*k := by
    intro k
    induction k with
    | zero => simp [tally]
    | succ k ih =>
      intro m
      have z := ih (by omega)
      have v := local_paid cl len r k m
      unfold Paid letters at v
      rw [tally,tally,tally,units]
      omega
  have ok : ∀ a ∈ T, site h a < p := fun _ m => (r.1 _ m).2.2.2.2.2
  have v := u p (by omega)
  rw [count_all _ ok l,count_all _ ok l,count_all _ ok l,units] at v
  unfold Paid letters
  omega

theorem circular_leaves (e : Star h (T.map Account.word)) (l : 11 ≤ h.length)
    (cl : ClosedAt 7 h) (c : Clean 7 (T.map Account.word)) (u : T.Pairwise Safe) :
    Paid T (13*(h.length-7) - (h.length-7)/4) := by
  apply circular_strong cl (by omega) (by omega)
  refine ⟨?_,u,apart_of_clean c⟩
  intro a m
  obtain ⟨i,j,k⟩ := e.2 a.word (mem_map_of_mem m)
  obtain ⟨z,y⟩ := position k e.1
  refine ⟨?_,?_,k.1,z,Nat.zero_le _,?_⟩
  · unfold width;omega
  · unfold width;omega
  unfold site;omega

theorem round_star {L : Bag} (e : Star h L) (l : 11 ≤ h.length)
    (n : Clean 7 (h::L)) (eq : T.map Account.word = h::L) (u : T.Pairwise Safe) :
    Paid T (84 - (h.length-7)/4) := by
  cases T with
  | nil => contradiction
  | cons a T =>
    obtain ⟨rfl,rfl⟩ := cons.inj eq
    by_cases ex : ∃ w, w ∈ T.map Account.word
    · obtain ⟨w,m⟩ := ex
      have cl := (e.2 w m).2.2.2.1
      unfold Clean at n
      rw [flatMap_cons,nodup_append] at n
      have z := circular_leaves e l cl n.2.1 (pairwise_cons.mp u).2
      simp only [Paid,letters,total,map_cons,sum_cons,length_cons] at z ⊢
      omega
    have : T = [] := by
      cases T with
      | nil => rfl
      | cons b T => exact (ex ⟨b.word,by simp⟩).elim
    subst T
    simp [Paid,letters,total]
    omega
end Overlap.Stars
