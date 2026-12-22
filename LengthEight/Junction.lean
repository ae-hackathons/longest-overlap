import LengthEight.Normalize
open List
namespace Overlap.Stars.Cuts
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {h y z u : W} {a m c d x : Nat}

def key : W → Nat
  | [r,s,t,i,v,w,b] => if r ≠ v then t else if s ≠ w then i else if t ≠ b then r else s
  | _ => 0

def Marked (m : Nat) (h : W) := ∀ v ∈ windows 6 h, key v = m

theorem mark_agrees {k : W} {n : Nat} (j : Meets h k)
    (p : Marked m h) (q : Marked n k) : m = n := by
  obtain ⟨_,_,v,l,b,e⟩ := j
  exact (p v (win_iff.mpr ⟨l,b⟩)).symm.trans (q v (win_iff.mpr ⟨l,e⟩))

def code (a m c d x : Nat) : Nat → Nat
  | 0 => a
  | 1 => m
  | 2 => c
  | 3 => d
  | _ => x

theorem different (nd : (windows 7 h).Nodup)
    (u : h ∈ cuts [a,m,c,d,a,m,c,x]) : d ≠ x := by
  intro e
  subst x
  let f := code a m c d d
  let w : W := [0,1,2,3,0,1,2,3]
  change h ∈ cuts (w.map f) at u
  rw [cutMap] at u
  obtain ⟨v,p,rfl⟩ := mem_map.mp u
  rw [winMap] at nd
  have k : (windows 7 v).Nodup :=
    Pairwise.of_map _ (fun _ _ t eq => t (congrArg _ eq)) nd
  exact (show ∀ v ∈ cuts [0,1,2,3,0,1,2,3], ¬(windows 7 v).Nodup by decide +kernel) v p k

theorem places (t : u ∈ windows 6 (cut [a,m,c,d,a,m,c,x] 0)) :
    u ∈ [[a,m,c,d,a,m,c],
      [m,c,d,a,m,c,x],
      [c,d,a,m,c,x,a],
      [d,a,m,c,x,a,m],
      [a,m,c,x,a,m,c],
      [m,c,x,a,m,c,d],
      [c,x,a,m,c,d,a],
      [x,a,m,c,d,a,m]] := by
  change u ∈ [[a,m,c,d,a,m,c],[m,c,d,a,m,c,x],[c,d,a,m,c,x,a],[d,a,m,c,x,a,m],[a,m,c,x,a,m,c],[m,c,x,a,m,c,d],[c,x,a,m,c,d,a],[x,a,m,c,d,a,m],[a,m,c,d,a,m,c]] at t
  simp only [mem_cons,not_mem_nil,or_false] at t ⊢
  rcases t with e|e|e|e|e|e|e|e|e <;> simp [e]

theorem read_key (f : d ≠ x) (t : u ∈ windows 6 (cut [a,m,c,d,a,m,c,x] 0)) :
    key u = m := by
  have k := places t
  simp only [mem_cons,not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [key,f,Ne.symm f]

theorem useRow {r : W × W × W} (mem : r ∈ rows) (f : Nat → Nat)
    (p : h ∈ cuts (r.1.map f)) (q : y ∈ cuts (r.2.1.map f)) (s : z ∈ cuts (r.2.2.map f)) :
    Pattern (f 1) h y z := by
  rw [cutMap] at p q s
  obtain ⟨i,j,e⟩ := mem_map.mp p
  obtain ⟨k,l,b⟩ := mem_map.mp q
  obtain ⟨v,w,t⟩ := mem_map.mp s
  exact ⟨r,f,mem,rfl,i,j,k,l,v,w,e.symm,b.symm,t.symm⟩

theorem classify (i : h ∈ cuts [a,m,c,d,a,m,c,x]) (j : y ∈ cuts [a,m,c,d])
    (k : u ∈ windows 6 (cut [a,m,c,d,a,m,c,x] 0))
    (l : z ∈ cuts (u.take 6)) (p : u = vertex (u.take 6)) : Pattern m h y z := by
  have cases' := places k
  simp only [mem_cons,not_mem_nil,or_false] at cases'
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have e : a = c := congrArg (fun w => w[6]?) p.symm |> Option.some.inj
    subst a
    exact useRow (r:=([2,1,2,3,2,1,2,4], [2,1,2,3], [2,1,2,3,2,1])) (by decide) (code c m c d x) i j l
  · have e : m = x := congrArg (fun w => w[6]?) p.symm |> Option.some.inj
    subst x
    exact useRow (r:=([0,1,2,3,0,1,2,1], [0,1,2,3], [1,2,3,0,1,2])) (by decide) (code a m c d m) i j l
  · have e : c = a := congrArg (fun w => w[6]?) p.symm |> Option.some.inj
    subst a
    exact useRow (r:=([2,1,2,3,2,1,2,4], [2,1,2,3], [2,3,2,1,2,4])) (by decide) (code c m c d x) i j l
  · have e : d = m := congrArg (fun w => w[6]?) p.symm |> Option.some.inj
    subst d
    exact useRow (r:=([0,1,2,1,0,1,2,4], [0,1,2,1], [1,0,1,2,4,0])) (by decide) (code a m c m x) i j l
  · have e : a = c := congrArg (fun w => w[6]?) p.symm |> Option.some.inj
    subst a
    exact useRow (r:=([2,1,2,3,2,1,2,4], [2,1,2,3], [2,1,2,4,2,1])) (by decide) (code c m c d x) i j l
  · have e : m = d := congrArg (fun w => w[6]?) p.symm |> Option.some.inj
    subst d
    exact useRow (r:=([0,1,2,1,0,1,2,4], [0,1,2,1], [1,2,4,0,1,2])) (by decide) (code a m c m x) i j l
  · have e : c = a := congrArg (fun w => w[6]?) p.symm |> Option.some.inj
    subst a
    exact useRow (r:=([2,1,2,3,2,1,2,4], [2,1,2,3], [2,4,2,1,2,3])) (by decide) (code c m c d x) i j l
  · have e : x = m := congrArg (fun w => w[6]?) p.symm |> Option.some.inj
    subst x
    exact useRow (r:=([0,1,2,3,0,1,2,1], [0,1,2,3], [1,0,1,2,3,0])) (by decide) (code a m c d m) i j l


def Pair4 (h y : W) := h.length = 15 ∧ y.length = 11 ∧ Meets h y
def Triple (h y z : W) := Pair4 h y ∧ z.length = 13 ∧ Meets h z

theorem four (b : u.length = 7) (p : u = vertex (u.take 4)) :
    ∃ a m c d : Nat, u = [a,m,c,d,a,m,c] := by
  obtain ⟨f,rfl⟩ := mapped b
  exact ⟨f 0,f 1,f 2,f 3,p⟩

theorem normalize (p : Pair4 h y) (nd : (windows 7 h).Nodup) :
    ∃ m, Marked m h ∧ ∀ z, z.length = 13 → Meets h z → Pattern m h y z := by
  obtain ⟨hl,yl,ch,cy,v,l,i,j⟩ := p
  obtain ⟨a,b⟩ := small (n:=4) cy yl (.inl rfl) (win_iff.mpr ⟨l,j⟩)
  obtain ⟨t,g,cov⟩ := big ch hl (win_iff.mpr ⟨l,i⟩)
  obtain ⟨r,m,s,d,rfl⟩ := four l b
  refine ⟨m,fun w e => read_key (different nd g) (cov w e),?_⟩
  rintro z zl ⟨_,cz,w,k,u,e⟩
  obtain ⟨q,f⟩ := small (n:=6) cz zl (.inr rfl) (win_iff.mpr ⟨k,e⟩)
  exact classify g a (cov w (win_iff.mpr ⟨k,u⟩)) q f

theorem exceptional {H A B : Account} {m : Nat}
    (p : Triple H.word A.word B.word) (t : Pattern m H.word A.word B.word)
    (s : [H,A,B].Pairwise Safe) :
    Paid [H,A,B] 0 ∨ (Paid [H,A,B] 6 ∧
      0 < total (exposedL [m]) [H,A,B] ∧ 0 < total (exposedR [m]) [H,A,B]) := by
  obtain ⟨⟨hl,al,meet⟩,bl,_⟩ := p
  have ha := (pairwise_cons.mp s).1 A (by simp)
  have hb := (pairwise_cons.mp s).1 B (by simp)
  have ab := (pairwise_cons.mp (pairwise_cons.mp s).2).1 B (by simp)
  have k := incident meet ha
  simp only [Paid,letters,total,map_cons,map_nil,sum_cons,sum_nil,length_cons,length_nil,hl,al,bl]
  by_cases h : 3 ≤ H.cost + A.cost + B.cost
  · left;omega
  right
  exact ⟨by omega,detected t ha hb ab (by omega) (by omega)⟩

end Overlap.Stars.Cuts
