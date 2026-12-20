import Overlap.Bounds
import Overlap.Circuits
open List
namespace Overlap
variable {x y u v a b c e : W} {k r d t i : Nat}

def ClosedAt (k : Nat) (w : W) :=
  ∃ z : W, z.length = k ∧ z <+: w ∧ z <:+ w

-- The letters between two bases of closed walks force a match.
theorem through (hx : ClosedAt k (a++u++b)) (hy : ClosedAt k (c++u++e))
    (hu : u.length = k) (bound : Bound r (a++u++b) (c++u++e)) :
    k ≤ a.length + e.length + r := by
  obtain ⟨z,lz,pz,sz⟩ := hx
  obtain ⟨w,lw,pw,sw⟩ := hy
  have p : z <+: a++u := by
    rcases prefix_or_prefix_of_prefix pz (prefix_append (a++u) b) with h|h
    · exact h
    have h' := h.length_le
    simp [hu,lz] at h'
    rw [h.eq_of_length (by simp only [length_append,hu,lz];omega)]
    exact prefix_refl _
  have s : w <:+ u++e := by
    rw [append_assoc] at sw
    rcases suffix_or_suffix_of_suffix sw (suffix_append c (u++e)) with h|h
    · exact h
    have h' := h.length_le
    simp [hu,lw] at h'
    rw [h.eq_of_length (by simp only [length_append,hu,lw];omega)]
    exact suffix_refl _
  obtain ⟨f,hf⟩ := p.trans (prefix_append _ e)
  obtain ⟨g,hg⟩ := s.trans (suffix_append a _)
  rw [append_assoc a] at hf
  have eq := hf.trans hg.symm
  have l := congrArg length hg
  simp [hu,lw] at l
  by_cases h : g.length ≤ z.length
  · have q : z.drop g.length <+: w := by
      have m := congrArg (drop g.length) eq
      rw [drop_append_of_le_length h,drop_left] at m
      exact ⟨f,m⟩
    have m := bound _ ((drop_suffix _ z).trans sz) (q.trans pw)
    rw [length_drop] at m
    omega
  omega

theorem forced_overlap (hx : ClosedAt k x) (hy : ClosedAt k y)
    (meet : ∃ u : W, u.length = k ∧ u <:+: x ∧ u <:+: y)
    (bound : Both r x y) :
    4*k ≤ x.length+y.length+2*r := by
  obtain ⟨u,l,⟨a,b,rfl⟩,⟨c,e,rfl⟩⟩ := meet
  have f := through hx hy l bound.1
  have g := through hy hx l bound.2
  simp only [length_append,l]
  omega

theorem meet_pair : ClosedAt (K d t) (Left d t i) ∧ ClosedAt (K d t) (Right d t i) ∧
    ∃ u : W, u.length = K d t ∧ u <:+: Left d t i ∧ u <:+: Right d t i := by
  refine ⟨⟨D d ++ Q d t i ++ [2] ++ A d,by simp [K];omega,?_,?_⟩,
    ⟨J d ++ J d ++ Q d t i ++ [tag i],by simp [K];omega,?_,?_⟩,
    B d t i,lenB ..,?_,?_⟩
  · exact ⟨J d ++ Q d t i ++ [2] ++ A d,by simp [Left,P,H,Q,R]⟩
  · exact ⟨D d ++ Q d t i ++ [2] ++ A d ++ [0],by simp [Left,P,H,Q,R,J]⟩
  · exact ⟨Z t ++ R d ++ [tag i],by simp [Right,Q]⟩
  · exact ⟨J d ++ J d ++ [tag i] ++ Z t ++ [1],by simp [Right,Q,R,A]⟩
  · exact ⟨D d ++ Q d t i ++ [2],[2] ++ A d,by simp [Left,P,H,Q,B]⟩
  · exact ⟨J d ++ J d ++ [tag i] ++ Z t,[tag i],by simp [Right,Q,B]⟩

theorem sharp (bound : Both r (Left d t i) (Right d t i)) : d+1 ≤ r := by
  obtain ⟨a,b,c⟩ := meet_pair (d:=d) (t:=t) (i:=i)
  have h := forced_overlap a b c bound
  simp only [lenLeft,lenRight,K] at h
  omega
/-- Two closed walks with a common vertex. The longer one takes at least
    k steps and the other at least ceil(k/2), where k = K+1.
    g budgets the output after a longest internal join. -/
def PairBudget (K n g : Nat) := ∃ (x y : W) (p q r : Nat),
  ClosedAt K x ∧ ClosedAt K y ∧
  (∃ u : W, u.length = K ∧ u <:+: x ∧ u <:+: y) ∧
  x.length = K+p ∧ y.length = K+q ∧
  K+1 ≤ p ∧ K+1 ≤ 2*q ∧ n=p+q ∧ Both r x y ∧ g+r=x.length+y.length

theorem realizes (d t i : Nat) :
    PairBudget (K d t) (N d t) (Bad d t i).length := by
  obtain ⟨a,b,c⟩ := meet_pair (d:=d) (t:=t) (i:=i)
  refine ⟨_,_,K d t+1,2*d+4+t,d+1,a,b,c,lenLeft ..,lenRight ..,
    Nat.le_refl _,?_,?_,⟨LtoR,RtoL⟩,?_⟩ <;> simp only [lenBad,lenLeft,lenRight,K,N] <;> omega

/-- Optimal per-input cost among such joins when k is 0 or 1 modulo four. -/
theorem ceiling {n g : Nat} (ht : t ≤ 1) (h : PairBudget (K d t) n g) :
    g*N d t ≤ (2*N d t+(d+1))*n := by
  obtain ⟨x,y,p,q,r,hx,hy,hm,lx,ly,hp,hq,hn,b,lg⟩ := h
  have f := forced_overlap hx hy hm b
  have a : 2*g ≤ 3*n + 2*K d t := by omega
  have m : N d t ≤ n := by unfold K N at *;omega
  have c := Nat.mul_le_mul_right (N d t) a
  have e := Nat.mul_le_mul_left (2*K d t) m
  have eq : 2*(2*N d t+(d+1)) = 3*N d t + 2*K d t := by unfold N K;omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← Nat.mul_assoc,← Nat.mul_assoc 2 (2*_+_),eq,Nat.add_mul]
  rw [Nat.add_mul,Nat.mul_assoc 3,Nat.mul_comm n,←Nat.mul_assoc 3] at c
  omega

theorem ceiling8 {n g : Nat} (h : PairBudget 7 n g) : g*12 ≤ 25*n :=
  ceiling (d:=0) (t:=0) (by decide) h
theorem ceiling9 {n g : Nat} (h : PairBudget 8 n g) : g*14 ≤ 29*n :=
  ceiling (d:=0) (t:=1) (by decide) h
end Overlap
