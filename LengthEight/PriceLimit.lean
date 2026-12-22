import LengthEight.ConnectedOrder
open List
namespace Overlap.Ordered
open Stars Stars.Passage Stars.Exchange
variable {I J : Bag} {x y opt : W} {F : W → Nat} {r : Nat}

theorem floor_length (nd : I.Nodup) (u : Uniform I) (c : Covers I opt) (n : I ≠ []) :
    I.length + 7 ≤ opt.length := by
  have a : I ⊆ windows 7 opt := fun _ m => win_iff.mpr ⟨u _ m,c _ m⟩
  have t := sublen nd a
  rw [size] at t
  have := length_pos_iff.mpr n
  omega

theorem tight_linked (nd : I.Nodup) (u : Uniform I) (m : Minimum I opt)
    (l : opt.length < I.length + 14) : Linked I := by
  rintro ⟨A,B,p,a,b,c⟩
  obtain ⟨x,y,h,k,e⟩ := opt_split nd u p c m
  have s := nodup_append.mp (p.nodup_iff.mp nd)
  have := floor_length s.1 (fun _ i => move_uniform u p _ (mem_append_left _ i)) h.1 a
  have := floor_length s.2.1 (fun _ i => move_uniform u p _ (mem_append_right _ i)) k.1 b
  have t := p.length_eq
  rw [length_append] at t;omega

theorem slack_cap (h : Lift25 71 F) (u : Uniform J) :
    sumPath (slack F) J + 96*gain J ≤ 672*(J.length-1) := by
  induction J with
  | nil => simp [gain,sumPath]
  | cons x J ih =>
    cases J with
    | nil => simp [gain,sumPath]
    | cons y J =>
      specialize ih (fun _ i => u _ (mem_cons_of_mem _ i))
      have a := u x (mem_cons_self ..)
      have b := u y (by simp)
      obtain ⟨_,w,p,q,l⟩ := overlap a b
      have t : slack F x y + 96*ov x y ≤ 672 := by
        have := h.1 (lastV x)
        unfold slack
        by_cases e : ov x y = 7
        · have d : lastV x = first y := by
            rw [suffix_iff_eq_drop,l,e] at p
            rw [prefix_iff_eq_take,l,e] at q
            exact p.symm.trans q
          rw [d];omega
        omega
      simp only [gain,sumPath,length_cons] at ih ⊢
      omega

theorem full_saturation (hr : 0 < r) (p : Best (Eight.input r) J) (h : Lift25 71 F) :
    sumPath (slack F) J = 0 := by
  have := (sharp_path hr p).1
  have z := slack_cap h (move_uniform (fun _ m => (win_iff.mp m).1) p.1)
  rw [←p.1.length_eq,Eight.family_size] at z
  omega

theorem closed_bill (A : List Nat) : pay risk7 (Live 0 0 A) = 32*A.length := by
  induction A with
  | nil => rfl
  | cons i A ih =>
    have h : risk7 (Left 0 0 i) = 0 := by
      unfold risk7;rw [lenLeft];simp [K]
    have k : risk7 (Right 0 0 i) = 32 := by
      have e : first (Right 0 0 i) = lastV (Right 0 0 i) := rfl
      simp [risk7,closedCost,e,K]
    change pay risk7 (Left 0 0 i::Right 0 0 i::Live 0 0 A) = _
    simp only [pay,map_cons,sum_cons,length_cons,h,k] at ih ⊢
    omega

theorem witness_layers (r : Nat) :
    let L := Live 0 0 (range r)
    Ready (Eight.input r) L ∧ Stopped L L ∧ pay risk7 L = 32*r := by
  have e := max_live (d:=0) (t:=0) (ids:=range r) (prev:=[]) (by simpa using nodup_range (n:=r))
  simp only [map_nil,append_nil] at e
  have q (d : Nat) (a : 1 ≤ d) : MaxAt d (Live 0 0 (range r)) := by
    apply Pairwise.imp _ e
    intro x y f
    exact ⟨fun _ s p => Nat.le_trans (f.1 _ s p) a,fun _ s p => Nat.le_trans (f.2 _ s p) a⟩
  have long : Long (Live 0 0 (range r)) := by
    intro w m
    obtain ⟨i,_,mw⟩ := mem_flatMap.mp m
    simp [Pieces] at mw
    rcases mw with rfl|rfl <;> simp [K]
  exact ⟨⟨⟨long,master_perm (d:=0) (t:=0) _⟩,q 6 (by decide)⟩,
    ⟨.perm (.refl _),q 5 (by decide)⟩,by simp [closed_bill]⟩

theorem price_limit (hr : 4 ≤ r) :
    Linked (Eight.input r) ∧ ¬ PathTest (Eight.input r) ∧
    (∀ J, Best (Eight.input r) J → ∀ F, Lift25 71 F → sumPath (slack F) J = 0) ∧
    ∀ g, Run (Eight.input r) [g] → g.length ≤ 25*r := by
  obtain ⟨nd,n,u,⟨v,c,e,t,_⟩,_⟩ := Eight.family_exact r (by omega)
  refine ⟨tight_linked nd u ⟨c,t⟩ (by omega),?_,fun _ p _ h => full_saturation (by omega) p h,
    fun _ m => by have := Eight.family_upper m;omega⟩
  intro f
  obtain ⟨a,b,d⟩ := witness_layers r
  obtain ⟨J,p,k⟩ := f _ _ a b
  have := (sharp_path (by omega) p).2
  omega
end Overlap.Ordered
