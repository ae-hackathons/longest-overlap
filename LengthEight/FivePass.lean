import LengthEight.AfterSix
open List
namespace Overlap.Stars.Passage
open Cuts
set_option maxRecDepth 4096
variable {I : Bag} {x y z u v : W} {a b : Account} {d e i j : Nat}

def mask (t : Nat) := if t=2 then 2 else 0
def bridge (d n i : Nat) := (ribbon d n i).map mask

theorem mask5 (p : Cycle 3 z) (q : Cycle 4 z) (l : z.length = 5) (t : Nat) (k : t < 4) :
    read z t = read z (mask t) := by
  have h := p 3 0 (by omega) (by omega) rfl
  have g := (p 1 4 (by omega) (by omega) rfl).trans (q 4 0 (by omega) (by omega) rfl)
  unfold read mask
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl|rfl <;> simp [h,g]

theorem bridge_at (h : Small d) (p : Cycle d x) (a : At x z i)
    (l : z.length = 5) (m : i ≤ 12) (s : Cycle 3 z) (t : Cycle 4 z) :
    x = (bridge d x.length i).map (read z) := by
  refine (model h p a (by unfold Small at h;omega) m).trans ?_
  rw [bridge,map_map]
  apply map_congr_left
  intro v hv
  obtain ⟨n,_,rfl⟩ := mem_map.mp hv
  exact mask5 s t l _ (by rcases h with rfl|rfl <;> omega)

def bridgeTest (d e : Nat) :=
  (times d).all fun n => (times e).all fun m =>
    (range (n-7)).all fun i => (range (m-7)).all fun j =>
      let x := bridge d n (i+3)
      let y := bridge e m j
      decide (12*(n+m) ≤ 100+25*(amount d n + amount e m)+6*(hit x y 7 + hit y x 7))

set_option maxHeartbeats 4000000 in
theorem bridge_checked : bridgeTest 3 4 && bridgeTest 4 3 := by decide +kernel

theorem at5 (r : u ∈ windows 7 x) (t : v ∈ windows 7 y)
    (s : z <:+ u) (p : z <+: v) (l : z.length = 5) :
    ∃ i j, i < x.length-7 ∧ j < y.length-7 ∧ At x z (i+3) ∧ At y z j := by
  obtain ⟨a,w,b,h⟩ := win_iff.mp r
  obtain ⟨c,k,m,g⟩ := win_iff.mp t
  obtain ⟨q,rfl⟩ := s
  obtain ⟨o,rfl⟩ := p
  have f : q.length = 3 := by rw [length_append,l] at a;omega
  subst x y
  refine ⟨w.length,k.length,by rw [length_append,length_append,a];omega,by rw [length_append,length_append,c];omega,?_,?_⟩
  · rw [←f,←length_append]
    exact at_of_eq (a:=w++q) (b:=b) (by simp [append_assoc])
  exact at_of_eq (a:=k) (b:=o++m) (by simp [append_assoc])

def bill (I : Bag) (a : Account) :=
  12*a.word.length - (25*(real I a.word).length + 6*a.cost)

theorem base_cost (h : Tile I x) : 0 < (real I x).length ∧
    12*x.length ≤ 25*(real I x).length + 71 := by
  obtain ⟨⟨l,_,d,t,p⟩,k⟩ := h
  have := k d t p
  unfold amount at this
  split at this <;> omega

theorem bill_bound (h : Tile I a.word) : bill I a ≤ 71 := by
  have := base_cost h
  unfold bill;omega

theorem no_high (s : Sound x) (t : Sound y) (c : Close x y)
    (no : ¬CommonEdge x y) (q : Both 5 x y) : False := by
  have o := close_opposite s t c no
    ⟨fun _ g h => Nat.le_trans (q.1 _ g h) (by decide),
     fun _ g h => Nat.le_trans (q.2 _ g h) (by decide)⟩
  have f := take_prefix 6 y
  rw [←o.xy] at f
  have := q.1 _ (drop_suffix ..) f
  rw [length_drop,o.lx] at this
  omega

theorem five_cost (ha : Tile I a.word) (hb : Tile I b.word)
    (s : Safe a b) (q : Both 5 a.word b.word) (no : ¬CommonEdge a.word b.word)
    (i : u ∈ windows 7 a.word) (j : v ∈ windows 7 b.word)
    (su : z <:+ u) (pr : z <+: v) (l : z.length = 5) :
    bill I a + bill I b ≤ 100 := by
  have ba := base_cost ha
  have bb := base_cost hb
  obtain ⟨⟨lx,nx,d,h,p⟩,fa⟩ := ha
  obtain ⟨⟨ly,ny,e,r,t⟩,fb⟩ := hb
  have ta := fa d h p
  have tb := fb e r t
  have ax := short_cycle p h nx
  have ay := short_cycle t r ny
  obtain ⟨m,n,k,o,atx,aty⟩ := at5 i j su pr l
  by_cases eq : d=e
  · subst e
    have w := same_contact lx ly ax ay h p t atx aty (by omega) no
      ⟨fun _ g h => Nat.le_trans (q.1 _ g h) (by decide),
       fun _ g h => Nat.le_trans (q.2 _ g h) (by decide)⟩
    have f := take_prefix 6 b.word
    rw [←w.xy] at f
    have := q.1 _ (drop_suffix ..) f
    rw [length_drop,w.lx] at this
    omega
  have cp := periodic p atx
  have ct := periodic t aty
  have zc : (Cycle 3 z ∧ Cycle 4 z) ∧ bridgeTest d e = true := by
    have test := Bool.and_eq_true _ _ |>.mp bridge_checked
    rcases h with rfl|rfl <;> rcases r with rfl|rfl
    · contradiction
    · exact ⟨⟨cp,ct⟩,test.1⟩
    · exact ⟨⟨ct,cp⟩,test.2⟩
    contradiction
  have a1 := bridge_at h p atx l (by unfold Small at h;omega) zc.1.1 zc.1.2
  have b1 := bridge_at r t aty l (by unfold Small at r;omega) zc.1.1 zc.1.2
  have chk := of_decide_eq_true (all_eq_true.mp (all_eq_true.mp (all_eq_true.mp (all_eq_true.mp zc.2
    _ (times_mem lx ax)) _ (times_mem ly ay)) _ (mem_range.mpr k)) _ (mem_range.mpr o))
  obtain ⟨f,g⟩ := s
  rw [a1,b1] at f g
  have := hit_le f 7
  have := hit_le g 7
  have := caps a b
  unfold bill
  omega

theorem crossing (ha : Tile I a.word) (hb : Tile I b.word)
    (s : Safe a b) (q : Both 5 a.word b.word) (no : ¬CommonEdge a.word b.word)
    (i : u ∈ real I a.word) (j : v ∈ real I b.word) (su : z <:+ u) (pr : z <+: v) :
    bill I a + bill I b + 50*z.length ≤ 350 := by
  have x := (mem_filter.mp i).1
  have y := (mem_filter.mp j).1
  by_cases h : 6 ≤ z.length
  · exact False.elim (no_high ha.1 hb.1 ⟨z,h,su.isInfix.trans (win_iff.mp x).2,
      pr.isInfix.trans (win_iff.mp y).2⟩ no q)
  by_cases l : z.length = 5
  · have := five_cost ha hb s q no x y su pr l
    omega
  have := bill_bound (a:=a) ha
  have := bill_bound (a:=b) hb
  omega
end Overlap.Stars.Passage
