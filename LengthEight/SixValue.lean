import LengthEight.OptimalOrder
open List
namespace Overlap.Ordered
open Stars Stars.Passage Stars.Exchange
variable {I L : Bag} {x y u v g opt : W} {T : List Account} {a b : Account}
set_option maxHeartbeats 1500000

def pre (x : W) := x.take 6
def post (x : W) := x.drop (x.length-6)
def Lift6 (F : W → Nat) := (∀ z, F z ≤ 46) ∧
  ∀ z : W, z.length = 7 → F (post z) ≤ 25 + F (pre z)

def leftPrice (x : W) := max 23 ((196-13*x.length)/2)
def rightPrice (x : W) := 46 - max 23 ((197-13*x.length)/2)
noncomputable def ask (T : List Account) (a : Account) := leftPrice a.word - inP T a
noncomputable def offer (T : List Account) (a : Account) := rightPrice a.word + outP T a

def risk6 (x : W) :=
  if pre x = post x then 150-13*x.length
  else if x.take 5 = x.drop (x.length-5) then 125-13*x.length else 0

theorem ask_le (h : 8 ≤ a.word.length) : ask T a ≤ 46 := by
  unfold ask leftPrice;omega

theorem paid_part (h : 8 ≤ a.word.length) :
    150 + offer T a ≤ 13*a.word.length + ask T a + 6*a.cost := by
  have k : inP T a + outP T a ≤ funds a.l + funds a.r := share_cost ..
  unfold funds at k
  unfold offer ask Account.cost leftPrice rightPrice
  repeat' first | omega | split at k

theorem check_cross (l : 8 ≤ x.length) (m : 8 ≤ y.length)
    (d : u.length ≤ 6) (p : u <:+ x) (q : u <+: y)
    (e : x ≠ y → u.length ≤ 5) :
    leftPrice y + 25*u.length ≤ 150 + rightPrice x + rebate x y u.length + risk6 x := by
  unfold leftPrice rightPrice rebate
  by_cases a : x=y
  · subst y
    rw [ite_eq_left rfl]
    by_cases r : u.length=6
    · rw [suffix_iff_eq_drop,r] at p
      rw [prefix_iff_eq_take,r] at q
      have t : pre x = post x := q.symm.trans p
      rw [risk6,ite_eq_left t]
      omega
    by_cases s : u.length=5
    · rw [suffix_iff_eq_drop,s] at p
      rw [prefix_iff_eq_take,s] at q
      rw [risk6,ite_eq_left (q.symm.trans p)]
      split <;> omega
    omega
  have := e a
  rw [ite_eq_right a]
  repeat' first | omega | split

def Offers (T : List Account) (z : W) (k : Nat) :=
  ∃ b ∈ T, ∃ u : W, u <:+ z ∧ u <+: b.word ∧ u.length ≤ 6 ∧
    k + 150 ≤ ask T b + 25*u.length

noncomputable def price (T : List Account) (z : W) :=
  Classical.choose (peak (Offers T z) 46)

theorem price_spec (T : List Account) (z : W) :
    price T z ≤ 46 ∧ (price T z=0 ∨ Offers T z (price T z)) ∧
    ∀ k, k ≤ 46 → Offers T z k → k ≤ price T z := Classical.choose_spec (peak (Offers T z) 46)

theorem price_lift (l : ∀ a ∈ T, 8 ≤ a.word.length) : Lift6 (price T) := by
  refine ⟨fun z => (price_spec T z).1,?_⟩
  intro z h
  obtain ⟨r,t,_⟩ := price_spec T (post z)
  rcases t with t|⟨a,i,u,s,p,b,w⟩
  · omega
  have := ask_le (T:=T) (l _ i)
  by_cases d : price T (post z) ≤ 25
  · omega
  obtain ⟨v,e⟩ := s.trans (show post z <:+ z from drop_suffix ..)
  have k := congrArg length e
  rw [length_append,h] at k
  have f : u.take (u.length-1) <:+ pre z := by
    refine ⟨v,?_⟩
    unfold pre
    rw [←e,take_append,take_of_length_le (show v.length ≤ 6 by omega),
      show 6-v.length=u.length-1 by omega]
  have m := (price_spec T (pre z)).2.2 (price T (post z)-25) (by omega)
    ⟨a,i,_,f,(take_prefix ..).trans p,by simp;omega,by simp;omega⟩
  omega

theorem both_of_mem {A : Bag} {d : Nat} (p : MaxAt d A) :
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Both d x y := by
  unfold MaxAt at p
  induction A with
  | nil => simp
  | cons x A ih =>
    obtain ⟨p,q⟩ := pairwise_cons.mp p
    intro a i b j e
    rcases mem_cons.mp i with rfl|ix
    · rcases mem_cons.mp j with rfl|j
      · contradiction
      exact p _ j
    rcases mem_cons.mp j with rfl|j
    · exact ⟨(p _ ix).2,(p _ ix).1⟩
    exact ih q _ ix _ j e

theorem charge_piece (l : ∀ a ∈ T, 8 ≤ a.word.length)
    (nd : (T.map Account.word).Nodup) (m : MaxAt 5 (T.map Account.word))
    (s : T.Pairwise Safe) (i : a ∈ T) :
    150 + price T (post a.word) ≤
      13*a.word.length + price T (pre a.word) + 6*a.cost + risk6 a.word := by
  have h := l _ i
  have k : (pre a.word).length=6 := by simp [pre];omega
  have e := (price_spec T (pre a.word)).2.2 (ask T a) (ask_le h)
    ⟨a,i,_,suffix_refl _,take_prefix 6 _,by rw [k];decide,by rw [k];omega⟩
  have c := paid_part (T:=T) h
  obtain ⟨_,t,_⟩ := price_spec T (post a.word)
  rcases t with t|⟨b,j,u,f,g,d,z⟩
  · omega
  have su := f.trans (show post a.word <:+ a.word from drop_suffix ..)
  have bb := rebate_bound s nd i j su g
  have r := check_cross h (l _ j) d su g (by
    intro n
    exact (both_of_mem m _ (mem_map_of_mem i) _ (mem_map_of_mem j) n).1 _ su g)
  unfold ask at z
  unfold offer at c
  omega
end Overlap.Ordered
