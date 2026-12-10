import ClassifierHallCrossing
import ClassifierHallThird
import ClassifierStripNode

/-!
# Six-vertex rungs at a reciprocal root of maximum five

Choose a nonbacktracking walk in the 2-factor on paired points. Each
point and its paired line are joined by their unique five-edge path.
Alternating its orientation gives two ordinary rails. Crossed remote
marks on the outer and inner neighbors persist between consecutive rungs.

Session sess-20261210-0059-a615.
-/

namespace Cage70.FiveStrip
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance
open Cage70.Geometry.FiveCycles Cage70.PerfectStrip Cage70.MaxRoot

structure Column (R : Inc) where
  x : V
  z : V
  t : V
  u : V
  m : V
  v : V
  paired : Pair R x z
  walk : FiveWalk R x z t u m v

variable {R : Inc} {a b : Column R}

def Next (a b : Column R) : Prop := Arc R a.x a.z b.x b.z

private theorem column_of_pair (h : ValidInc 35 R) (bound : Bounded R)
    {x z : V} (p : Pair R x z) : ∃ a : Column R, a.x = x ∧ a.z = z := by
  obtain ⟨t,u,m,v,w⟩ := walk_exists h bound p
  exact ⟨⟨x,z,t,u,m,v,p,w⟩,rfl,rfl⟩

theorem extend_column (h : ValidInc 35 R) (bound : Bounded R)
    (a : Column R) (previous : V) : ∃ b : Column R, Next a b ∧ previous ≠ b.x := by
  obtain ⟨y,l,v,k,ne,_,ay,av,_⟩ := two_out h bound a.paired
  by_cases eq : previous = y
  · obtain ⟨b,bx,bz⟩ := column_of_pair h bound av.2.1
    refine ⟨b, ?_, ?_⟩
    · unfold Next
      rw [bx,bz]
      exact av
    · rw [eq,bx]
      exact ne
  · obtain ⟨b,bx,bz⟩ := column_of_pair h bound ay.2.1
    refine ⟨b, ?_, ?_⟩
    · unfold Next
      rw [bx,bz]
      exact ay
    · rw [bx]
      exact eq

structure Trace (R : Inc) where
  col : ℕ → Column R
  step : ∀ i, Next (col i) (col (i+1))
  points : ∀ i, (col i).x ≠ (col (i+2)).x
  lines : ∀ i, (col i).z ≠ (col (i+2)).z

theorem trace_of_heavy (h : ValidInc 35 R) (bound : Bounded R)
    {x l : V} (e : Heavy R x l) : Nonempty (Trace R) := by
  obtain ⟨z,p,_⟩ := (heavy_iff h bound).mp e
  obtain ⟨first,_,_⟩ := column_of_pair h bound p
  obtain ⟨second,step,_⟩ := extend_column h bound first first.x
  let adv (a b : Column R) := Classical.choose (extend_column h bound b a.x)
  let w (n : ℕ) := Nat.rec (motive := fun _ => Column R × Column R)
    (first,second) (fun _ v => (v.2,adv v.1 v.2)) n
  let c (i : ℕ) := (w i).1
  have care (i : ℕ) : Next (c (i+1)) (c (i+2)) ∧ (c i).x ≠ (c (i+2)).x :=
    Classical.choose_spec (extend_column h bound (w i).2 (w i).1.x)
  refine ⟨⟨c, ?_, fun i => (care i).2, ?_⟩⟩
  · intro i
    cases i with
    | zero => exact step
    | succ n => exact (care n).1
  · intro i eq
    have p' : Pair R (c i).x (c (i+2)).z := eq ▸ (c i).paired
    exact (care i).2 (pair_injective h bound p' (c (i+2)).paired)

theorem trace_of_maximal (h : ValidInc 35 R) (tree : HasTree 35 R)
    (hm : IsMaximal tailEdges R) (five : tailEdges R = 5) : Nonempty (Trace R) := by
  have score : rootEdges R 20 26 = tailEdges R := root_eq_tail h tree
  exact trace_of_heavy h (bounded_of_maximal h hm five.le)
    (x := 20) (l := 26) ⟨tree 20 26 (by decide),score.trans five⟩

def raw (a : Column R) : Fin 6 → Node :=
  ![(false,a.x),(true,a.t),(false,a.u),(true,a.m),(false,a.v),(true,a.z)]

def Outer (p : Fin 6) : Prop := p = 0 ∨ p = 5
def Mark (p : Fin 6) : Prop := p = 0 ∨ p = 1 ∨ p = 4 ∨ p = 5

private theorem across (h : ValidInc 35 R) (bound : Bounded R) (c : Crossed R)
    (n : Next a b) : Next b a :=
  (reciprocal_iff h bound).mp c a.x a.z b.x b.z n

private theorem dual_crossed (h : ValidInc 35 R) (bound : Bounded R) (c : Crossed R) :
    Crossed (FiveCycles.flip R) := by
  intro z x l y n
  have rev := (reciprocal_iff h bound).mp c y l x z (arc_flip h.transpose n)
  exact rev.2.2.1

theorem raw_far (h : ValidInc 35 R) (bound : Bounded R) (c : Crossed R)
    (n : Next a b) {p : Fin 6} (mark : Mark p) :
    Far R (raw a p) (raw b p) := by
  have rev := across h bound c n
  have ta := walk_third h bound a.paired a.walk
  have tb := walk_third h bound b.paired b.walk
  rcases mark with rfl | rfl | rfl | rfl
  · exact ⟨rfl,(arc_far h bound n).1⟩
  · exact ⟨rfl,third_distant h bound c n ta.1 tb.1⟩
  · exact ⟨rfl,third_distant h.transpose (bounded_flip bound) (dual_crossed h bound c)
      (arc_flip h rev) (third_flip ta.2) (third_flip tb.2)⟩
  · exact ⟨rfl,(arc_far h bound rev).2⟩

private theorem raw_vertical (a : Column R) {p q : Fin 6} (e : p.val + 1 = q.val) :
    Adj R (raw a p) (raw a q) := by
  have cases : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 3) ∨
      (p = 3 ∧ q = 4) ∨ (p = 4 ∧ q = 5) := by omega
  obtain ⟨xt,ut,um,vm,vz⟩ := a.walk
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨(by decide : false ≠ true),xt⟩
  · exact ⟨(by decide : true ≠ false),ut⟩
  · exact ⟨(by decide : false ≠ true),um⟩
  · exact ⟨(by decide : true ≠ false),vm⟩
  · exact ⟨(by decide : false ≠ true),vz⟩

private theorem raw_vertical_ne (a : Column R) {p q : Fin 6} (e : p.val + 2 = q.val) :
    raw a p ≠ raw a q := by
  have cases : (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 3) ∨
      (p = 2 ∧ q = 4) ∨ (p = 3 ∧ q = 5) := by omega
  obtain ⟨xt,ut,um,vm,vz⟩ := a.walk
  intro eq
  have same := congrArg Prod.snd eq
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · change a.x = a.u at same
    exact forbid_three a.paired (same.symm ▸ um : R a.x a.m = true) vm vz
  · change a.t = a.m at same
    exact forbid_three a.paired (same ▸ xt : R a.x a.m = true) vm vz
  · change a.u = a.v at same
    exact forbid_three a.paired xt (same ▸ ut : R a.v a.t = true) vz
  · change a.m = a.z at same
    exact forbid_three a.paired xt ut (same ▸ um : R a.u a.z = true)

private theorem raw_rail (h : ValidInc 35 R) (bound : Bounded R) (c : Crossed R)
    (n : Next a b) {p : Fin 6} (e : Outer p) :
    Adj R (raw a p) (raw b p.rev) := by
  rcases e with rfl | rfl
  · exact ⟨(by decide : false ≠ true),n.2.2.1⟩
  · exact ⟨(by decide : true ≠ false),(across h bound c n).2.2.1⟩

private theorem raw_corner (h : ValidInc 35 R) (bound : Bounded R) (c : Crossed R)
    (n : Next a b) {p q : Fin 6} (e : Outer p)
    (adj : p.val + 1 = q.val ∨ q.val + 1 = p.val) :
    raw a q ≠ raw b p.rev := by
  have special := walk_third h bound a.paired a.walk
  intro eq
  have same := congrArg Prod.snd eq
  rcases e with rfl | rfl
  · have one : q = 1 := by omega
    subst q
    change a.t = b.z at same
    exact special.1.2 (same.symm ▸ n.2.2)
  · have four : q = 4 := by omega
    subst q
    change a.v = b.x at same
    exact special.2.2 (same.symm ▸ (across h bound c n).2.2)

def orient (i : ℕ) (p : Fin 6) : Fin 6 :=
  if i % 2 = 0 then p else p.rev

private theorem oriented_reverse (i : ℕ) (p : Fin 6) :
    orient (i+1) p = (orient i p).rev := by
  unfold orient
  split_ifs with a b c
  · omega
  · exact (Fin.rev_rev p).symm
  · rfl
  · omega

private theorem oriented_outer (i : ℕ) {p : Fin 6} (ep : Outer p) :
    Outer (orient i p) := by
  unfold orient
  split_ifs
  · exact ep
  · rcases ep with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem oriented_mark (i : ℕ) {p : Fin 6} (ep : Mark p) :
    Mark (orient i p) := by
  unfold orient
  split_ifs
  · exact ep
  · rcases ep with rfl | rfl | rfl | rfl <;> unfold Mark <;> decide

private theorem oriented_step (i : ℕ) {p q : Fin 6}
    (pq : p.val + 1 = q.val ∨ q.val + 1 = p.val) :
    (orient i p).val + 1 = (orient i q).val ∨
    (orient i q).val + 1 = (orient i p).val := by
  unfold orient
  split_ifs
  · exact pq
  · simp only [Fin.val_rev]
    omega

/-- A sequence in physical rail order, with all edge and turn conditions. -/
structure Ladder (R : Inc) (F : ℕ → Fin 6 → Node) : Prop where
  start : (F 0 0).1 = false
  vertical : ∀ (i : ℕ) (p q : Fin 6), p.val + 1 = q.val → Adj R (F i p) (F i q)
  rail : ∀ (i : ℕ) (p : Fin 6), Outer p → Adj R (F i p) (F (i+1) p)
  vertical_ne : ∀ (i : ℕ) (p q : Fin 6), p.val + 2 = q.val → F i p ≠ F i q
  rail_ne : ∀ (i : ℕ) (p : Fin 6), Outer p → F i p ≠ F (i+2) p
  right : ∀ (i : ℕ) (p q : Fin 6), Outer p → (p.val + 1 = q.val ∨ q.val + 1 = p.val) →
    F i q ≠ F (i+1) p
  left : ∀ (i : ℕ) (p q : Fin 6), Outer p → (p.val + 1 = q.val ∨ q.val + 1 = p.val) →
    F (i+1) q ≠ F i p
  far : ∀ (i : ℕ) (p : Fin 6), Mark p → Far R (F i p) (F (i+1) p.rev)
  paired : ∀ i, pointCount (side R (F i 0).1) (F i 0).2 (F i 5).2 = 2

theorem ladder_of_trace (h : ValidInc 35 R) (bound : Bounded R) (c : Crossed R)
    (t : Trace R) : ∃ F, Ladder R F := by
  refine ⟨fun i p => raw (t.col i) (orient i p), ?_⟩
  constructor
  · rfl
  · intro i p q e
    rcases oriented_step i (Or.inl e : p.val + 1 = q.val ∨ q.val + 1 = p.val) with a | a
    · exact raw_vertical _ a
    · exact adj_symm (raw_vertical _ a)
  · intro i p ep
    change Adj R (raw (t.col i) (orient i p)) (raw (t.col (i+1)) (orient (i+1) p))
    rw [oriented_reverse]
    exact raw_rail h bound c (t.step i) (oriented_outer i ep)
  · intro i p q e
    dsimp only [orient]
    split_ifs
    · exact raw_vertical_ne _ e
    · exact (raw_vertical_ne (t.col i) (p := q.rev) (q := p.rev)
        (by simp only [Fin.val_rev]; omega)).symm
  · intro i p ep
    change raw (t.col i) (orient i p) ≠ raw (t.col (i+2)) (orient (i+2) p)
    rw [oriented_reverse (i+1), oriented_reverse, Fin.rev_rev]
    have ep' := oriented_outer i ep
    intro eq
    have same := congrArg Prod.snd eq
    rcases ep' with left | right
    · rw [left] at same
      exact t.points i same
    · rw [right] at same
      exact t.lines i same
  · intro i p q ep pq
    change raw (t.col i) (orient i q) ≠ raw (t.col (i+1)) (orient (i+1) p)
    rw [oriented_reverse]
    exact raw_corner h bound c (t.step i) (oriented_outer i ep) (oriented_step i pq)
  · intro i p q ep pq
    have cut := raw_corner h bound c (across h bound c (t.step i))
      (oriented_outer (i+1) ep) (oriented_step (i+1) pq)
    rw [oriented_reverse i p, Fin.rev_rev] at cut
    exact cut
  · intro i p ep
    change Far R (raw (t.col i) (orient i p)) (raw (t.col (i+1)) (orient (i+1) p.rev))
    rw [oriented_reverse]
    have eq : (orient i p.rev).rev = orient i p := by
      unfold orient
      split_ifs <;> simp
    rw [eq]
    exact raw_far h bound c (t.step i) (oriented_mark i ep)
  · intro i
    dsimp only [orient]
    split_ifs
    · exact (t.col i).paired
    · exact pair_flip h (t.col i).paired

theorem ladder_of_maximal {b c : Fin 3 → Vector V 35}
    (catalogue : Catalogue)
    (classified : ∀ S : Inc, ValidInc 35 S → HasTree 35 S →
      tailBlock S = patternOf 4396 → Supports b c S)
    (h : ValidInc 35 R) (tree : HasTree 35 R)
    (hm : IsMaximal tailEdges R) (five : tailEdges R = 5)
    (bad : ¬ Supports b c R) : ∃ F, Ladder R F := by
  have bound := bounded_of_maximal h hm five.le
  obtain ⟨t⟩ := trace_of_maximal h tree hm five
  exact ladder_of_trace h bound (crossed_of_4396 catalogue classified h bound bad) t

end Cage70.FiveStrip
#print axioms Cage70.FiveStrip.extend_column
#print axioms Cage70.FiveStrip.trace_of_heavy
#print axioms Cage70.FiveStrip.trace_of_maximal
#print axioms Cage70.FiveStrip.raw_far
#print axioms Cage70.FiveStrip.ladder_of_trace
#print axioms Cage70.FiveStrip.ladder_of_maximal
