import LengthEight.ExampleStar
open List
namespace Overlap.Stars
abbrev Labels := Nat → W → Nat
abbrev Classes := Nat → List Nat

/-- At level t, a shift of at most t letters must preserve the label. -/
def Respects (I : Bag) (F : Labels) :=
  ∀ t, 1 ≤ t → t ≤ 7 → ∀ x ∈ I, ∀ y ∈ I, F t x ≠ F t y → Bound (7-t) x y

def Present (I : Bag) (F : Labels) (C : Classes) :=
  ∀ t, 1 ≤ t → t ≤ 7 → (C t).Nodup ∧ C t ⊆ I.map (F t)

def levels (C : Classes) : Nat → Nat
  | 0 => 0
  | t+1 => levels C t + (C (t+1)).length

variable {I : Bag} {F : Labels} {C : Classes} {x y v : W} {d : Nat}

theorem shift_cover (e : x = v.take 8) (l : x.length = 8) (m : y.length = 8)
    (h : y <:+: v) (u : Bound (7-d) x y) (b : d ≤ 7) :
    y <:+: v.drop (d+1) := by
  obtain ⟨a,z,rfl⟩ := h
  have p : d+1 ≤ a.length := by
    apply Classical.byContradiction
    intro r
    have g : x.drop a.length <+: y := by
      rw [e,drop_take,append_assoc,drop_left,take_append_of_le_length (by omega)]
      exact take_prefix ..
    have w := u _ (drop_suffix _ _) g
    rw [length_drop] at w
    omega
  rw [append_assoc,drop_append_of_le_length p]
  exact ⟨_,z,append_assoc ..⟩

def shrink (J : Bag) (F : Labels) (C : Classes) (x : W) (t : Nat) :=
  if F t x ∈ J.map (F t) then C t else (C t).erase (F t x)

theorem reduce_labels (e : Present I F C) :
    Present (I.erase x) F (shrink (I.erase x) F C x) := by
  intro t l u
  obtain ⟨nd,sub⟩ := e t l u
  unfold shrink
  split
  · next h =>
      refine ⟨nd,?_⟩
      intro a ha
      obtain ⟨w,m,rfl⟩ := mem_map.mp (sub ha)
      by_cases q : w=x
      · rwa [q]
      exact mem_map_of_mem ((mem_erase_of_ne q).mpr m)
  · refine ⟨nd.erase _,?_⟩
    intro a ha
    obtain ⟨w,m,rfl⟩ := mem_map.mp (sub (erase_subset ha))
    have q : w ≠ x := by rintro rfl;exact nd.not_mem_erase ha
    exact mem_map_of_mem ((mem_erase_of_ne q).mpr m)

theorem loss (J : Bag)
    (r : ∀ t, t ≤ 7 → F t x ∉ J.map (F t) → t ≤ d) :
    levels C 7 ≤ levels (shrink J F C x) 7 + d := by
  suffices z : ∀ k, k ≤ 7 →
      levels C k ≤ levels (shrink J F C x) k + min k d by
    have := z 7 (by decide);omega
  intro k
  induction k with
  | zero => simp [levels]
  | succ k ih =>
    intro h
    have := ih (by omega)
    rw [levels,levels]
    unfold shrink at *
    split
    · omega
    · next p =>
      have := r _ h p
      by_cases m : F (k+1) x ∈ C (k+1)
      · rw [length_erase_of_mem m];omega
      rw [erase_of_not_mem m];omega

theorem multilevel (nd : I.Nodup) (u : ∀ x ∈ I, x.length = 8)
    (r : Respects I F) (e : Present I F C) (c : Covers I v) :
    I.length + levels C 7 ≤ v.length := by
  generalize hlen : v.length = k
  induction k using Nat.strongRecOn generalizing I C v with
  | ind k ih =>
    subst k
    by_cases n : I = []
    · subst I
      have z : ∀ k, k ≤ 7 → levels C k = 0 := by
        intro k
        induction k with
        | zero => simp [levels]
        | succ k f =>
          intro h
          have a := e (k+1) (by omega) h
          have := a.1.length_le_of_subset a.2
          simp at this
          simp [levels,f (by omega),this]
      simp [z]
    obtain ⟨w,m⟩ := exists_mem_of_ne_nil _ n
    have g := (c _ m).length_le
    rw [u _ m] at g
    let x := v.take 8
    have l : x.length=8 := by simp [x,g]
    by_cases a : x ∈ I
    · let J := I.erase x
      obtain ⟨d,b,f,t⟩ := peak (fun k => F k x ∉ J.map (F k)) 7
      have cc : Covers J (v.drop (d+1)) := by
        intro y hy
        have m' : y ∈ I := erase_subset hy
        apply shift_cover (x:=x) rfl l (u _ m') (c _ m') _ b
        by_cases zero : d=0
        · subst d
          exact disjoint_bound (K:=7) (by
            intro z h k
            have i := win_iff.mp h
            have j := win_iff.mp k
            have eq : z=x := i.2.eq_of_length (by omega)
            have eq' : z=y := j.2.eq_of_length (by have := u _ m';omega)
            exact nd.not_mem_erase (a:=x) (show x ∈ J by rwa [←eq,eq']))
        exact r _ (by omega) b _ a _ m' (fun q => (f.resolve_left zero) (q.symm ▸ mem_map_of_mem hy))
      have rr : Respects J F :=
        fun i lo hi w h y k => r i lo hi w (erase_subset h) y (erase_subset k)
      have z := ih (v.drop (d+1)).length (by simp;omega) (nd.erase x)
        (fun _ h => u _ (erase_subset h)) rr (reduce_labels e) cc rfl
      have j := loss (C:=C) J t
      unfold J at j
      rw [length_drop,length_erase_of_mem a] at z
      omega
    have cc : Covers I (v.drop 1) := by
      intro y hy
      apply shift_cover (d:=0) (x:=x) rfl l (u _ hy) (c _ hy) _ (by decide)
      intro z s p
      have i := s.length_le
      apply Classical.byContradiction
      intro k
      have y' := u y hy
      have q := s.eq_of_length (by omega)
      have w' := p.eq_of_length (by omega)
      apply a
      rwa [←q,w']
    have := ih (v.drop 1).length (by simp;omega) nd u r e cc rfl
    rw [length_drop] at this
    omega
end Overlap.Stars
