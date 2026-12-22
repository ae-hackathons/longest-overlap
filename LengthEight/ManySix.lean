import LengthEight.FreeSix
open List
namespace Overlap.Stars.Cuts
set_option maxHeartbeats 800000
variable {h a b c d e : Account} {x y z v u : W} {f : Nat → Nat}
  {T : List Account}

def Leg (x z : W) := z.length = 13 ∧ Meets x z

theorem source (p : Pair4 x y) (nd : (windows 7 x).Nodup) :
    ∃ v ∈ bases, ∃ f : Nat → Nat, ∃ h ∈ cuts v, ∃ a ∈ cuts (v.take 4),
      x = h.map f ∧ y = a.map f ∧
      ∀ z, Leg x z → ∃ w ∈ pool v, z = w.map f := by
  obtain ⟨hl,yl,ch,cy,u,l,i,j⟩ := p
  obtain ⟨a,b⟩ := small (n:=4) cy yl (.inl rfl) (win_iff.mpr ⟨l,j⟩)
  obtain ⟨t,g,cov⟩ := big ch hl (win_iff.mpr ⟨l,i⟩)
  obtain ⟨r,m,s,d,rfl⟩ := four l b
  obtain ⟨v,vb,f,eq₁,eq₂,all⟩ := library (a:=r) (m:=m) (c:=s) (different nd g)
  change x ∈ cuts [r,m,s,d,r,m,s,t] at g
  change y ∈ cuts [r,m,s,d] at a
  rw [eq₁,cutMap] at g
  rw [eq₂,cutMap] at a
  obtain ⟨h,hv,eh⟩ := mem_map.mp g
  obtain ⟨k,kv,ek⟩ := mem_map.mp a
  refine ⟨v,vb,f,h,hv,k,kv,eh.symm,ek.symm,?_⟩
  rintro z ⟨zl,_,cz,w,u,o,t⟩
  obtain ⟨q,j⟩ := small (n:=6) cz zl (.inr rfl) (win_iff.mpr ⟨u,t⟩)
  obtain ⟨w,m,r⟩ := mem_map.mp (all w (cov w (win_iff.mpr ⟨u,o⟩)) j z q)
  exact ⟨w,m,r.symm⟩

theorem cheap (p : Safe b c) (l : b.cost = 0) (m : c.cost = 0)
    (i : b.word = u.map f) (j : c.word = v.map f) : apart0 u v = true := by
  have x := p.1
  have y := p.2
  rw [i,j] at x y
  have k := caps b c
  have a := hit_le x 7
  have d := hit_le y 7
  simp [apart0]
  omega

theorem lower (p : Safe h a) (q : Safe h b) (r : Safe h c) (s : Safe a b) (t : Safe a c)
    (l : b.cost = 0) (m : c.cost = 0)
    (i : h.word = x.map f) (j : a.word = y.map f)
    (k : b.word = u.map f) (o : c.word = v.map f) :
    billBound x y u v ≤ h.cost+a.cost := by
  have zero {w z : Account} {U V : W} (a : Safe w z) (b : z.cost = 0)
      (c : w.word = U.map f) (d : z.word = V.map f) :
      hit U V 7 ≤ w.r ∧ hit V U 7 ≤ w.l := by
    unfold Safe at a
    rw [c,d] at a
    have t₁ := hit_le a.1 7
    have t₂ := hit_le a.2 7
    unfold cap at t₁ t₂
    unfold Account.cost at b
    omega
  have A := zero q l i k
  have B := zero r m i o
  have C := zero s l j k
  have D := zero t m j o
  unfold Safe at p
  rw [i,j] at p
  have L := hit_le p.1 7
  have R := hit_le p.2 7
  have sum := caps h a
  have side : max (cap h a) (cap a h) + min a.r h.l + min a.l h.r ≤ h.cost+a.cost := by
    unfold cap Account.cost
    omega
  unfold billBound
  simp only
  have mono {a b c d : Nat} (A : a ≤ c) (B : b ≤ d) : min a b ≤ min c d := by omega
  have larger {a b c d : Nat} (A : a ≤ c) (B : b ≤ d) : max a b ≤ max c d := by omega
  have α : min (max (hit y u 7) (hit y v 7)) (max (hit u x 7) (hit v x 7)) ≤ min a.r h.l :=
    mono (Nat.max_le.mpr ⟨C.1,D.1⟩) (Nat.max_le.mpr ⟨A.2,B.2⟩)
  have β : min (max (hit u y 7) (hit v y 7)) (max (hit x u 7) (hit x v 7)) ≤ min a.l h.r :=
    mono (Nat.max_le.mpr ⟨C.2,D.2⟩) (Nat.max_le.mpr ⟨A.1,B.1⟩)
  refine Nat.max_le.mpr ⟨?_,Nat.max_le.mpr ⟨by omega,?_⟩⟩
  · unfold Account.cost
    omega
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (larger L R) α) β) side

theorem free_cost (p : Pair4 h.word a.word) (nd : (windows 7 h.word).Nodup)
    (s : (h::a::T).Pairwise Safe)
    (t : ∀ b ∈ T, Leg h.word b.word ∧ b.cost = 0) (n : 2 ≤ T.length) :
    2 + T.length ≤ h.cost + a.cost := by
  obtain ⟨V,k,F,H,i,A,j,x,y,q⟩ := source p nd
  obtain ⟨ha,z⟩ := pairwise_cons.mp s
  obtain ⟨at',s⟩ := pairwise_cons.mp z
  have r {b c : Account} (l : b ∈ T) (m : c ∈ T) {u v : W}
      (B : b.word = u.map F) (C : c.word = v.map F) : billBound H A u v ≤ h.cost+a.cost :=
    lower (ha _ (mem_cons_self ..)) (ha _ (mem_cons_of_mem _ l)) (ha _ (mem_cons_of_mem _ m))
      (at' _ l) (at' _ m) (t _ l).2 (t _ m).2 x y B C
  have M {b c : Account} (l : b ∈ T) (m : c ∈ T) {u v : W}
      (B : b.word = u.map F) (C : c.word = v.map F) (u' : Safe b c) : apart0 u v = true :=
    cheap u' (t _ l).2 (t _ m).2 B C
  have Q (b : Account) (l : b ∈ T) := q _ (t b l).1
  match T with
  | [] | [_] => simp at n
  | b::c::U =>
    have l : b ∈ b::c::U := by simp
    have m : c ∈ b::c::U := by simp
    obtain ⟨B,kb,eb⟩ := Q b l
    obtain ⟨C,kc,ec⟩ := Q c m
    obtain ⟨sb,sc⟩ := pairwise_cons.mp s
    obtain ⟨sc,sd⟩ := pairwise_cons.mp sc
    have test := all_eq_true.mp (all_eq_true.mp (all_eq_true.mp free_check V k) B kb) C kc
    rw [M l m eb ec (sb _ (mem_cons_self ..)),Bool.not_true,Bool.false_or] at test
    obtain ⟨duo,next⟩ := Bool.and_eq_true_iff.mp test
    cases U with
    | nil =>
      exact Nat.le_trans (of_decide_eq_true (all_eq_true.mp (all_eq_true.mp duo H i) A j)) (r l m eb ec)
    | cons d U =>
      have o : d ∈ b::c::d::U := by simp
      obtain ⟨D,kd,ed⟩ := Q d o
      have test := all_eq_true.mp next D kd
      rw [M l o eb ed (sb _ (by simp)),M m o ec ed (sc _ (by simp)),
        Bool.not_true,Bool.false_or,Bool.false_or] at test
      obtain ⟨trio,last⟩ := Bool.and_eq_true_iff.mp test
      cases U with
      | nil =>
        exact Nat.le_trans (of_decide_eq_true (all_eq_true.mp (all_eq_true.mp trio H i) A j))
          (Nat.max_le.mpr ⟨r l m eb ec,Nat.max_le.mpr ⟨r m o ec ed,r l o eb ed⟩⟩)
      | cons e U =>
        have u : e ∈ b::c::d::e::U := by simp
        obtain ⟨E,ke,ee⟩ := Q e u
        have test := all_eq_true.mp last E ke
        simp only [M l u eb ee (sb _ (by simp)),M m u ec ee (sc _ (by simp)),
          M o u ed ee ((pairwise_cons.mp sd).1 _ (by simp)),Bool.not_true,Bool.false_or] at test
        contradiction
end Overlap.Stars.Cuts
