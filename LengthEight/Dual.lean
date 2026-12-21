import LengthEight.ExitCost
open List
namespace Overlap
variable {T : List Account} {I L : Bag} {a : Account} {x g opt : W}

/-- Any upper estimate on a word's border, with matches capped at seven. -/
def Border (w : W) (j : Nat) :=
  ∀ v : W, v <:+ w → v <+: w → v.length ≤ 7 → v.length ≤ j

def discount (i : Nat) (a : Account) := max a.l ((a.r+i)/2)
def debit (i : Nat) (a : Account) := max a.r ((a.l+1-i)/2)

theorem arithmetic (a : Account) :
    discount 0 a + debit 0 a + discount 1 a + debit 1 a ≤ 3*a.cost := by
  unfold discount debit Account.cost;omega

theorem cancelled {b : Account} {i : Nat} (hi : i ≤ 1) :
    cap a b ≤ debit i a + discount i b := by
  unfold cap debit discount;omega

theorem choose_price (T : List Account) (i : Nat) :
    ∃ b : W → Nat, (∀ a ∈ T, b a.word ≤ discount i a) ∧
      ∀ y ∈ T.map Account.word, ∃ a ∈ T, a.word = y ∧ b y = discount i a := by
  classical
  induction T with
  | nil => exact ⟨fun _ => 0,by simp,by simp⟩
  | cons a T ih =>
    obtain ⟨b,h,k⟩ := ih
    let v := if a.word ∈ T.map Account.word then min (discount i a) (b a.word) else discount i a
    let f := fun w => if w = a.word then v else b w
    refine ⟨f,?_,?_⟩
    · intro x m
      rcases mem_cons.mp m with rfl|m
      · simp [f,v];split <;> omega
      have g := h x m
      by_cases e : x.word = a.word
      · have n : a.word ∈ T.map Account.word := e ▸ mem_map_of_mem m
        rw [e] at g
        simp [f,e,v,n];omega
      simpa [f,e] using g
    · intro y m
      rw [map_cons] at m
      by_cases eq : y = a.word
      · subst y
        by_cases n : a.word ∈ T.map Account.word
        · by_cases t : discount i a ≤ b a.word
          · exact ⟨a,mem_cons_self ..,rfl,by simp [f,v,n,Nat.min_eq_left t]⟩
          obtain ⟨x,mx,u,r⟩ := k _ n
          exact ⟨x,mem_cons_of_mem _ mx,u,by simp [f,v,n];omega⟩
        exact ⟨a,mem_cons_self ..,rfl,by simp [f,v,n]⟩
      obtain ⟨x,mx,u,r⟩ := k y ((mem_cons.mp m).resolve_left eq)
      exact ⟨x,mem_cons_of_mem _ mx,u,by simp [f,eq,r]⟩

variable {j : W → Nat}
theorem one_price (s : T.Pairwise Safe) (e : T.map Account.word = L)
    (l : ∀ w ∈ L, 7 < w.length) (v : ∀ w ∈ L, Border w (j w))
    (i : Nat) (hi : i ≤ 1) :
    ∃ F : W → Nat, Lift F 7 ∧
      ∀ a ∈ T, a.word.length ≤ mass F a.word + j a.word + discount i a + debit i a := by
  obtain ⟨b,h,k⟩ := choose_price T i
  refine ⟨height L b,rising L b,?_⟩
  intro a m
  have p : a.word ∈ L := e ▸ mem_map_of_mem m
  have z := l _ p
  have start : 7 ≤ height L b (first a.word) + discount i a := by
    have u : (first a.word).length = 7 := by simp [first,Nat.le_of_lt z]
    have d := h _ m
    by_cases o : 7 ≤ b a.word
    · omega
    have t := (height_spec L b (first a.word)).2.2 (7-b a.word) (by omega)
      ⟨_,p,first a.word,suffix_refl _,take_prefix ..,by omega,by omega⟩
    omega
  have w := telescope (rising L b) (Nat.le_of_lt z)
  obtain ⟨_,f,_⟩ := height_spec L b (lastV a.word)
  rcases f with f|⟨y,mh,u,g,r,t,q⟩
  · omega
  have suffix := g.trans (show lastV a.word <:+ a.word from drop_suffix ..)
  by_cases eq : a.word = y
  · subst y
    have d := v _ p u suffix r t
    have := h _ m
    omega
  rw [e] at k
  obtain ⟨x,mx,rfl,jx⟩ := k _ mh
  have bnd := (safe_of_mem s m mx eq).1 u suffix r
  have := cancelled (a:=a) (b:=x) hi
  omega

theorem two_prices {F G : W → Nat} (e : T.map Account.word = L)
    (p : ∀ a ∈ T, a.word.length ≤ mass F a.word + j a.word + discount 0 a + debit 0 a)
    (q : ∀ a ∈ T, a.word.length ≤ mass G a.word + j a.word + discount 1 a + debit 1 a) :
    2 * letters T ≤ pay (mass F) L + pay (mass G) L + 2*pay j L + 3*total Account.cost T := by
  subst L
  induction T with
  | nil => simp [letters,pay,total]
  | cons a T ih =>
    have r := ih (fun _ m => p _ (mem_cons_of_mem _ m)) (fun _ m => q _ (mem_cons_of_mem _ m))
    have x := p _ (mem_cons_self ..)
    have y := q _ (mem_cons_self ..)
    have h := arithmetic a
    simp only [pay,letters,total,map_cons,sum_cons] at r ⊢
    omega

theorem universal (r : Ready I L) (run : Run L [g]) (nd : I.Nodup)
    (c : Covers I opt) (pos : 7 ≤ opt.length) (v : ∀ w ∈ L, Border w (j w)) :
    12*g.length + 13*I.length + 21*pay IsOpen L + 126 ≤
      25*opt.length + 56*L.length + 4*pay j L := by
  obtain ⟨T,e,s,y⟩ := ledger run
  obtain ⟨F,hf,p⟩ := one_price s e r.1.1 v 0 (by decide)
  obtain ⟨G,hg,q⟩ := one_price s e r.1.1 v 1 (by decide)
  have u := two_prices e p q
  have uniform : ∀ w ∈ I, w.length = 8 := by
    intro w hw
    obtain ⟨_,_,a⟩ := mem_flatMap.mp (r.1.2.mem_iff.mp hw)
    exact (win_iff.mp a).1
  have f := lower_mass hf nd uniform c pos
  have t := lower_mass hg nd uniform c pos
  rw [pay_windows r.1] at f t
  have a := open_count r nd c pos
  have b := letters_eq e
  have d := window_sum (L:=L) (fun _ m => Nat.le_of_lt (r.1.1 _ m))
  rw [←r.1.2.length_eq] at d
  unfold letters at u b
  omega
end Overlap
