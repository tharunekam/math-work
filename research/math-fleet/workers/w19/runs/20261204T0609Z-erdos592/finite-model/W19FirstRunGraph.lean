/-
Turn the finite-word exclusion into an actual symmetric triangle-free graph
on streams of numerically placed leaves. Keys orient the edge order.
-/
import W19FirstRunExclusion
namespace W19FirstRunGraph
open W19FirstRunInvariant W19FirstRunExclusion

def readPair (z : Nat) : List Nat → Option Nat
  | [] => some z
  | a::w => (pair z a).bind (fun t => readPair t w)

def project (lo hi e : Nat) : Option Nat :=
  let k := role lo hi e
  if k < 8 then some k else none

private theorem unroll (lo hi z e : Nat) (w : List Nat) :
    readPair z ((e::w).filterMap (project lo hi)) =
      (pair z (role lo hi e)).bind (fun t => readPair t (w.filterMap (project lo hi))) := by
  by_cases h : role lo hi e < 8
  · simp [project,h,readPair]
  · have eq : pair z (role lo hi e) = some z := by
      simp [pair,Nat.le_of_not_gt h]
    simp [project,h,eq]

theorem mergeReads (w : List Nat) (a b c x y z : Nat)
    (ha : readPair a (w.filterMap (project 0 1)) = some x)
    (hb : readPair b (w.filterMap (project 0 2)) = some y)
    (hc : readPair c (w.filterMap (project 1 2)) = some z) :
    run (a,b,c) w = some (x,y,z) := by
  induction w generalizing a b c with
  | nil => cases ha; cases hb; cases hc; rfl
  | cons e w ih =>
    rw [unroll] at ha hb hc
    cases e1 : pair a (role 0 1 e) <;> simp [e1] at ha
    cases e2 : pair b (role 0 2 e) <;> simp [e2] at hb
    cases e3 : pair c (role 1 2 e) <;> simp [e3] at hc
    simpa [run,advance,e1,e2,e3] using ih _ _ _ ha hb hc

/-- A symbol h:Fin 4 represents gap h.val+1. The key may be specialized
to the smallest numerical leaf label. Finite support is unnecessary for
triangle-freeness; ordinary finite vertices stabilize their sampled word. -/
structure Vertex where
  key : Nat
  leaf : Nat → Option (Fin 4)

def emit (o : Nat) : Option (Fin 4) → List Nat
  | none => []
  | some h => [4*o+h.val]

theorem projectEmit (lo hi o : Nat) (x : Option (Fin 4)) :
    (emit o x).filterMap (project lo hi) =
      if o=lo then emit 0 x else if o=hi then emit 1 x else [] := by
  cases x with
  | none => split <;> (try split) <;> rfl
  | some h =>
    have d : (4*o+h.val)/4=o := by omega
    have m : (4*o+h.val)%4=h.val := by omega
    have h0 : h.val<8 := by omega
    have h1 : 4+h.val<8 := by omega
    have er : project lo hi (4*o+h.val) = (if o=lo then some h.val else if o=hi then some (4+h.val) else none) := by
      unfold project role
      rw [d,m]
      split <;> (try split) <;> simp_all
    simp only [emit,List.filterMap_cons,er,List.filterMap_nil]
    split <;> (try split) <;> simp_all

def pairWord (x y : Vertex) (n : Nat) := (List.range n).flatMap
  (fun t => emit 0 (x.leaf t) ++ emit 1 (y.leaf t))

def tripleWord (x y z : Vertex) (n : Nat) := (List.range n).flatMap
  (fun t => emit 0 (x.leaf t) ++ emit 1 (y.leaf t) ++ emit 2 (z.leaf t))

theorem fibres (x y z : Vertex) (n : Nat) :
    (tripleWord x y z n).filterMap (project 0 1)=pairWord x y n ∧
    (tripleWord x y z n).filterMap (project 0 2)=pairWord x z n ∧
    (tripleWord x y z n).filterMap (project 1 2)=pairWord y z n := by
  simp [tripleWord,pairWord,List.filterMap_flatMap,List.filterMap_append,projectEmit]

private theorem emitLt (o : Nat) (ho : o<3) (x : Option (Fin 4)) (e : Nat) (h : e ∈ emit o x) : e<12 := by
  cases x with
  | none => exact (List.not_mem_nil h).elim
  | some v =>
    have eq : e=4*o+v.val := List.mem_singleton.mp h
    omega

theorem tripleWordLt (x y z : Vertex) (n e : Nat) (h : e ∈ tripleWord x y z n) : e<12 := by
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp ht with h1|h3
  · rcases List.mem_append.mp h1 with h1|h2
    · exact emitLt 0 (by decide) _ _ h1
    · exact emitLt 1 (by decide) _ _ h2
  · exact emitLt 2 (by decide) _ _ h3

def Arc (x y : Vertex) := x.key<y.key ∧ ∃ n, ∀ m≥n, readPair 0 (pairWord x y m) = some 52
def Adj (x y : Vertex) := Arc x y ∨ Arc y x

theorem symm {x y : Vertex} (h : Adj x y) : Adj y x := h.symm
theorem irrefl (x : Vertex) : ¬Adj x x := by rintro (h|h) <;> exact (Nat.lt_irrefl _ h.1)

theorem noOrderedTriangle {x y z : Vertex} (ab : Arc x y) (ac : Arc x z) (bc : Arc y z) : False := by
  obtain ⟨_,n,hn⟩ := ab
  obtain ⟨_,m,hm⟩ := ac
  obtain ⟨_,k,hk⟩ := bc
  let l := max n (max m k)
  obtain ⟨h1,h2,h3⟩ := fibres x y z l
  exact no_triangle_word (tripleWord x y z l) (tripleWordLt x y z l)
    (mergeReads _ 0 0 0 52 52 52 (h1.symm ▸ hn l (by simp [l]))
      (h2.symm ▸ hm l (by simp [l])) (h3.symm ▸ hk l (by simp [l])))

theorem triangleFree {x y z : Vertex} (hxy : Adj x y) (hyz : Adj y z) (hzx : Adj z x) : False := by
  rcases hxy with hab|hba <;> rcases hyz with hbc|hcb <;> rcases hzx with hca|hac
  all_goals first
    | exact noOrderedTriangle (x:=x) (y:=y) (z:=z) (by assumption) (by assumption) (by assumption)
    | exact noOrderedTriangle (x:=x) (y:=z) (z:=y) (by assumption) (by assumption) (by assumption)
    | exact noOrderedTriangle (x:=y) (y:=x) (z:=z) (by assumption) (by assumption) (by assumption)
    | exact noOrderedTriangle (x:=y) (y:=z) (z:=x) (by assumption) (by assumption) (by assumption)
    | exact noOrderedTriangle (x:=z) (y:=x) (z:=y) (by assumption) (by assumption) (by assumption)
    | exact noOrderedTriangle (x:=z) (y:=y) (z:=x) (by assumption) (by assumption) (by assumption)
    | have h1 := hab.1; have h2 := hbc.1; have h3 := hca.1; omega
    | have h1 := hba.1; have h2 := hcb.1; have h3 := hac.1; omega

end W19FirstRunGraph
