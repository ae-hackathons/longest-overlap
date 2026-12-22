import LengthEight.Shadows
open List
namespace Overlap.Stars.Passage
variable {T : List Account} {I J : Bag} {v w x y g opt : W} {F H : W → Nat}

/-- Directional charges separating successive selected occurrences in any cover. -/
def Prices (I : Bag) (F H : W → Nat) :=
  ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ∀ z : W, z <:+ x → z <+: y →
    4*z.length ≤ 16 + H x + F y

theorem advance (p : Prices I F H) (i : x ∈ I) (j : y ∈ I)
    (e : x = v.take 8) (l : x.length = 8) (ne : x ≠ y)
    (s : w <:+ v.drop 1) (t : y = w.take 8) :
    4*w.length + 16 ≤ 4*v.length + H x + F y := by
  obtain ⟨z,f⟩ := s
  have len := congrArg length f
  rw [length_append,length_drop] at len
  have m := (show x <+: v by rw [e];exact take_prefix ..).length_le
  have q : x.drop (z.length+1) <+: y := by
    rw [e,drop_take,show z.length+1 = 1+z.length by omega,←drop_drop,←f,drop_left,t]
    rw [←Nat.min_eq_left (show 8-(1+z.length) ≤ 8 by omega),←take_take]
    exact take_prefix ..
  have := p _ i _ j ne _ (drop_suffix ..) q
  rw [length_drop] at this
  omega

theorem visit (p : Prices I F H) (nd : I.Nodup) (u : ∀ x ∈ I, x.length = 8)
    (c : Covers I v) (ne : I ≠ []) :
    ∃ w : W, w <:+ v ∧ w.take 8 ∈ I ∧
      16*I.length + 16 + F (w.take 8) ≤ 4*w.length + pay F I + pay H I := by
  generalize el : v.length = n
  induction n using Nat.strongRecOn generalizing v I with
  | ind n ih =>
    subst n
    obtain ⟨z,m⟩ := exists_mem_of_ne_nil _ ne
    have vl := (c _ m).length_le
    rw [u _ m] at vl
    let x := v.take 8
    let J := I.erase x
    have sl : (v.drop 1).length < v.length := by simp;omega
    have q : Covers J (v.drop 1) := skip nd u c
    by_cases i : x ∈ I
    · have e : I.Perm (x::J) := perm_cons_erase i
      have f : pay F I = F x + pay F J := pay_perm e
      have h : pay H I = H x + pay H J := pay_perm e
      have b : I.length = J.length + 1 := e.length_eq
      refine ⟨v,suffix_refl _,i,?_⟩
      change _ + F x ≤ _
      by_cases k : J = []
      · rw [k] at b
        simp at b
        omega
      have t : Prices J F H := fun _ m _ n => p _ (erase_subset m) _ (erase_subset n)
      obtain ⟨w,s,j,a⟩ := ih _ sl t (nd.erase _) (fun _ l => u _ (erase_subset l)) q k rfl
      have dif : x ≠ w.take 8 := fun r => nd.not_mem_erase (a:=x)
        (show x ∈ J by rwa [r])
      have := advance p i (erase_subset j) rfl (u _ i) dif s rfl
      omega
    have e : J = I := erase_of_not_mem i
    rw [e] at q
    obtain ⟨w,a,d,g⟩ := ih _ sl p nd u q ne rfl
    exact ⟨w,a.trans (drop_suffix ..),d,g⟩

def Surcharge (I : Bag) (F H : W → Nat) :=
  ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ∀ z : W, z <:+ x → z <+: y →
    z.length ≤ 5 + H x + F y

theorem unique_acc (nd : (T.map Account.word).Nodup) {a b : Account}
    (i : a ∈ T) (j : b ∈ T) (eq : a.word = b.word) : a = b := by
  induction T with
  | nil => contradiction
  | cons z T ih =>
    rw [map_cons,nodup_cons] at nd
    rcases mem_cons.mp i with rfl|i'
    · rcases mem_cons.mp j with rfl|j'
      · rfl
      exact False.elim (nd.1 (eq.symm ▸ mem_map_of_mem j'))
    rcases mem_cons.mp j with rfl|j'
    · exact False.elim (nd.1 (eq ▸ mem_map_of_mem i'))
    exact ih nd.2 i' j'

theorem select_rate (nd : (T.map Account.word).Nodup) (f : Account → Nat) :
    ∃ K : W → Nat, ∀ a ∈ T, K a.word = f a := by
  classical
  have sel (x : W) : ∃ n, ∀ a ∈ T, a.word = x → n = f a := by
    by_cases e : ∃ a ∈ T, a.word = x
    · obtain ⟨a,i,rfl⟩ := e
      exact ⟨f a,fun b j t => congrArg f (unique_acc nd i j t.symm)⟩
    exact ⟨0,fun a i h => False.elim (e ⟨a,i,h⟩)⟩
  exact ⟨fun x => Classical.choose (sel x),fun a m => Classical.choose_spec (sel _) a m rfl⟩

theorem account_pay {U V : W → Nat} (f : ∀ a ∈ T, U a.word + V a.word ≤ a.cost) :
    pay U (T.map Account.word) + pay V (T.map Account.word) ≤ total Account.cost T := by
  induction T with
  | nil => simp [pay,total]
  | cons a T ih =>
    have k := ih (fun _ m => f _ (mem_cons_of_mem _ m))
    have := f _ (mem_cons_self ..)
    simp only [pay,total,map_cons,sum_cons] at k ⊢
    omega

theorem prices_exist (s : T.Pairwise Safe) (nd : (T.map Account.word).Nodup)
    (l : ∀ a ∈ T, a.word.length = 8) :
    ∃ U V : W → Nat, pay U (T.map Account.word) + pay V (T.map Account.word) ≤ total Account.cost T ∧
      ∀ x ∈ T.map Account.word, ∀ y ∈ T.map Account.word, x ≠ y → Match x y 5 → 4 ≤ V x + U y := by
  obtain ⟨U,i⟩ := select_rate nd (left T)
  obtain ⟨V,j⟩ := select_rate nd (right T)
  refine ⟨U,V,account_pay ?_,?_⟩
  · intro a m
    rw [i a m,j a m]
    exact (rates_le _ _ _ _).1
  intro x m y n h k
  obtain ⟨a,r,rfl⟩ := mem_map.mp m
  obtain ⟨b,t,rfl⟩ := mem_map.mp n
  rw [j _ r,i _ t]
  exact five_rate s l (unique_acc nd) r t h k

theorem pay_add (U F : W → Nat) (I : Bag) :
    pay (fun x => U x + 4*F x) I = pay U I + 4*pay F I := by
  induction I with
  | nil => simp [pay]
  | cons a I ih =>
    simp only [pay,map_cons,sum_cons] at ih ⊢
    omega

theorem perturbation (nd : I.Nodup) (u : ∀ x ∈ I, x.length = 8)
    (c : Covers I opt) (run : Run I [g]) (tax : Surcharge I F H) :
    2*g.length + 16 ≤ 4*opt.length + 4*(pay F I + pay H I) := by
  have ne : I ≠ [] := by
    intro eq
    subst I
    have := long_opt (opt:=[]) run u (by simp [Covers])
    contradiction
  obtain ⟨T,rfl,s,q⟩ := ledger run
  have l : ∀ a ∈ T, a.word.length = 8 := fun a i => u _ (mem_map_of_mem i)
  have len : total (fun a => a.word.length) T = 8*T.length := by
    clear q nd u ne c s tax run
    induction T with
    | nil => rfl
    | cons a T ih =>
      have := ih (fun _ m => l _ (mem_cons_of_mem _ m))
      have := l _ (mem_cons_self ..)
      simp only [total,map_cons,sum_cons,length_cons] at *;omega
  obtain ⟨U,V,f,h⟩ := prices_exist s nd l
  have p : Prices (T.map Account.word) (fun x => U x + 4*F x) (fun x => V x + 4*H x) := by
    intro x i y j r z a b
    dsimp only
    by_cases w : 5 ≤ z.length
    · have := h x i y j r ⟨z,a,b,w⟩
      have := tax _ i _ j r z a b
      omega
    omega
  obtain ⟨w,t,_,z⟩ := visit p nd u c ne
  rw [pay_add,pay_add,length_map] at z
  have := t.length_le
  omega
end Overlap.Stars.Passage
