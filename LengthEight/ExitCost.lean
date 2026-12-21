import LengthEight.Potential
open List
namespace Overlap
variable {L I : Bag} {x y g opt : W}

theorem peak (P : Nat → Prop) (n : Nat) :
    ∃ b, b ≤ n ∧ (b=0 ∨ P b) ∧ (∀ k, k ≤ n → P k → k ≤ b) := by
  induction n with
  | zero => exact ⟨0,by omega,.inl rfl,fun _ u _ => u⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨_,Nat.le_refl _,.inr h,fun _ u _ => u⟩
    obtain ⟨b,j,k,e⟩ := ih
    refine ⟨b,by omega,k,fun a ha f => e a ?_ f⟩
    have : a ≠ n+1 := fun eq => h (eq ▸ f)
    omega

def OptionAt (L : Bag) (discount : W → Nat) (z : W) (k : Nat) :=
  ∃ y ∈ L, ∃ u : W, u <:+ z ∧ u <+: y ∧ u.length ≤ 7 ∧ k + discount y ≤ u.length

noncomputable def height (L : Bag) (discount : W → Nat) (z : W) :=
  Classical.choose (peak (OptionAt L discount z) 7)
variable {b : W → Nat}

theorem height_spec (L : Bag) (b : W → Nat) (z : W) :
    height L b z ≤ 7 ∧ (height L b z = 0 ∨ OptionAt L b z (height L b z)) ∧
    (∀ k, k ≤ 7 → OptionAt L b z k → k ≤ height L b z) :=
  Classical.choose_spec (peak (OptionAt L b z) 7)

theorem shift {u : W} (h : x.length = 8) (s : u <:+ lastV x) (p : u <+: y)
    (pos : 0 < u.length) :
    ∃ v : W, v <:+ first x ∧ v <+: y ∧ v.length+1 = u.length := by
  obtain ⟨a,e⟩ := s.trans (show lastV x <:+ x from drop_suffix ..)
  have v := congrArg length e
  rw [length_append,h] at v
  refine ⟨u.take (u.length-1),⟨a,?_⟩,(take_prefix ..).trans p,by simp;omega⟩
  unfold first
  rw [←e,take_append,take_of_length_le (show a.length ≤ 7 by omega),show 7-a.length = u.length-1 by omega]

theorem rising (L : Bag) (b : W → Nat) : Lift (height L b) 7 := by
  refine ⟨fun z => (height_spec L b z).1,?_⟩
  intro x hx
  obtain ⟨_,e,_⟩ := height_spec L b (lastV x)
  rcases e with e|⟨y,m,u,s,p,l,h⟩
  · omega
  by_cases t : height L b (lastV x) = 0
  · omega
  obtain ⟨v,i,j,r⟩ := shift hx s p (by omega)
  have g := (height_spec L b (first x)).2.2 (height L b (lastV x)-1) (by omega)
    ⟨y,m,v,i,j,by omega,by omega⟩
  omega

def Exit (L : Bag) (b : W → Nat) (x : W) (k : Nat) :=
  k + b x ≤ 7 ∧ ∀ y ∈ L, ∀ u : W, u <:+ x → u <+: y → u.length ≤ 7 →
    k + u.length + b x ≤ 7 + b y

theorem guaranteed {k : Nat} (h : Exit L b x k) (m : x ∈ L) (l : 7 < x.length) :
    x.length + k ≤ mass (height L b) x + 7 := by
  have q := telescope (rising L b) (Nat.le_of_lt l)
  have e : 7 ≤ height L b (first x) + b x := by
    by_cases v : 7 ≤ b x
    · omega
    have u : (first x).length = 7 := by simp [first, Nat.le_of_lt l]
    have t := (height_spec L b (first x)).2.2 (7-b x) (by omega)
      ⟨x,m,first x,suffix_refl _,take_prefix ..,by omega,by omega⟩
    omega
  obtain ⟨_,z,_⟩ := height_spec L b (lastV x)
  rcases z with z|⟨y,a,u,s,p,r,i⟩
  · have := h.1;omega
  have t := h.2 y a u (s.trans (drop_suffix ..)) p r
  omega


variable {f : W → Nat}
theorem exit_sum (p : Decomp I L) (h : ∀ x ∈ L, Exit L b x (f x))
    (nd : I.Nodup) (c : Covers I opt) (pos : 7 ≤ opt.length) :
    I.length + pay f L ≤ opt.length := by
  have uniform : ∀ w ∈ I, w.length = 8 := by
    intro w hw
    obtain ⟨_,_,a⟩ := mem_flatMap.mp (p.2.mem_iff.mp hw)
    exact (win_iff.mp a).1
  have t := lower_mass (rising L b) nd uniform c pos
  rw [pay_windows p] at t
  have each : ∀ w ∈ L, (windows 7 w).length + f w ≤ mass (height L b) w := by
    intro w m
    have l := p.1 w m
    have v := guaranteed (h w m) m l
    rw [size];omega
  rw [p.2.length_eq]
  suffices (L.flatMap (windows 7)).length + pay f L ≤ pay (mass (height L b)) L by omega
  generalize height L b = a at each ⊢
  clear h p t
  induction L with
  | nil => simp [pay]
  | cons w L ih =>
    have e := each _ (mem_cons_self ..)
    have j := ih (fun _ m => each _ (mem_cons_of_mem _ m))
    simp only [flatMap_cons,length_append,pay,map_cons,sum_cons] at j ⊢
    omega

def IsOpen (w : W) : Nat := if first w = lastV w then 0 else 1

theorem open_exit (p : Ready I L) (m : x ∈ L) : Exit L (fun _ => 0) x (IsOpen x) := by
  have l := p.1.1 x m
  simp only [Exit,IsOpen,Nat.add_zero]
  split
  · exact ⟨by decide,fun _ _ _ _ _ t => by omega⟩
  next n =>
    refine ⟨by decide,?_⟩
    intro y my u s t h
    by_cases ne : x = y
    · subst y
      by_cases eq : u.length = 7
      · rw [prefix_iff_eq_take] at t
        rw [suffix_iff_eq_drop] at s
        rw [eq] at s t
        exact (n (t.symm.trans s)).elim
      omega
    have g := p.2
    clear p
    induction L with
    | nil => contradiction
    | cons z L ih =>
      obtain ⟨i,j⟩ := pairwise_cons.mp g
      rcases mem_cons.mp m with rfl|m'
      · rcases mem_cons.mp my with rfl|my'
        · contradiction
        have := (i _ my').1 u s t
        omega
      rcases mem_cons.mp my with rfl|my'
      · have := (i _ m').2 u s t
        omega
      exact ih m' my' j

theorem open_count (p : Ready I L) (nd : I.Nodup) (c : Covers I opt)
    (pos : 7 ≤ opt.length) : I.length + pay IsOpen L + 6 ≤ opt.length := by
  have uniform : ∀ w ∈ I, w.length = 8 := by
    intro w hw
    obtain ⟨_,_,a⟩ := mem_flatMap.mp (p.1.2.mem_iff.mp hw)
    exact (win_iff.mp a).1
  let F := fun z => (height L (fun _ => 0) z - 6)
  have lift : Lift F 1 := ⟨fun z => by have := (height_spec L (fun _ => 0) z).1;unfold F;omega,fun z _ => by have := (height_spec L (fun _ => 0) (lastV z)).1;unfold F;omega⟩
  have t := lower_mass lift nd uniform c pos
  rw [pay_windows p.1] at t
  have each : ∀ w ∈ L, (windows 7 w).length + IsOpen w ≤ mass F w := by
    intro w m
    have l := p.1.1 w m
    have v := open_exit p m
    have k := telescope lift (Nat.le_of_lt l)
    have hi : F (first w) = 1 := by
      have e : (first w).length = 7 := by simp [first,Nat.le_of_lt l]
      have g := (height_spec L (fun _ => 0) (first w)).2.2 7 (by decide)
        ⟨w,m,first w,suffix_refl _,take_prefix ..,by omega,by simp [e]⟩
      have := (height_spec L (fun _ => 0) (first w)).1
      unfold F;omega
    rw [size]
    by_cases eq : first w = lastV w
    · have := lift.1 (lastV w);simp [IsOpen,eq];omega
    have u := guaranteed v m l
    have j := telescope (rising L (fun _ => 0)) (Nat.le_of_lt l)
    have q := (height_spec L (fun _ => 0) (first w)).1
    simp [IsOpen,eq] at u ⊢
    unfold F at *
    omega
  rw [p.1.2.length_eq]
  suffices (L.flatMap (windows 7)).length + pay IsOpen L ≤ pay (mass F) L by omega
  clear t p lift
  generalize F = a at each ⊢
  induction L with
  | nil => simp [pay]
  | cons w L ih =>
    have e := each _ (mem_cons_self ..)
    have j := ih (fun _ m => each _ (mem_cons_of_mem _ m))
    simp only [flatMap_cons,length_append,pay,map_cons,sum_cons] at j ⊢
    omega
end Overlap
