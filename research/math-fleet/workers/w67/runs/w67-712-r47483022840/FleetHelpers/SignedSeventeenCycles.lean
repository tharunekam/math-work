prelude
import Init.Omega
import Init.Data.List.Basic

namespace FleetHelpers.SignedSeventeenCycles

/-- The exact signed deletion constants at the putative value 380. -/
theorem signed_constants :
    17*313-14*380=1 ∧ 16*255-13*313=11 ∧ 16*255-13*312=24 ∧
    15*204=12*255 ∧ (380:Int)-3*67+3*9=206 ∧
    (380:Int)-4*67+6*9=166 ∧ (380:Int)-5*67+10*9=135 := by decide

theorem zero_pair_triangle (x p q : Int) (tight : 206-p-q-x=204) :
    x=2-p-q := by omega

theorem zero_graph_triangle_free (x : Int) (hi : x≤1) (tight : x=2) : False := by omega

/-- The four regular triples on a zero-pair cycle come in opposite equal pairs. -/
theorem cycle_diagonals (p q : Int) (pp : 1≤p) (pq : 1≤q)
    (four : 166-p-q-(2*(2-p)+2*(2-q))≤161)
    (tetrahedron : ¬(2-p=1 ∧ 2-q=1)) :
    (p=1 ∧ q=2) ∨ (p=2 ∧ q=1) := by
  have cap : p+q≤3 := by omega
  by_cases pOne : p=1
  · left
    refine ⟨pOne, ?_⟩
    by_cases qOne : q=1
    · exact False.elim (tetrahedron ⟨by omega, by omega⟩)
    · omega
  · right
    constructor <;> omega

theorem common_if_large (p q x : Int) (big : 3≤p) (other : 0≤q)
    (valid : -1≤x) (tight : x=2-p-q) : p=3 ∧ q=0 := by omega

/-- Two regular zero-neighbours of an endpoint of a large pair give a forbidden diagonal. -/
theorem regular_pair_le_two (p q₁ q₂ x₁ x₂ : Int) (one : 0≤q₁ ∧ -1≤x₁ ∧ x₁=2-p-q₁)
    (two : 0≤q₂ ∧ -1≤x₂ ∧ x₂=2-p-q₂)
    (cycle : q₁=0 → q₂=0 → p=1 ∨ p=2) : p≤2 := by
  by_cases big : 3≤p
  · have c₁ := common_if_large p q₁ x₁ big one.1 one.2.1 one.2.2
    have c₂ := common_if_large p q₂ x₂ big two.1 two.2.1 two.2.2
    have alternatives := cycle c₁.2 c₂.2
    rcases alternatives with h | h <;> omega
  · omega

/-- Three common neighbours of a heavy pair must themselves form a fork. -/
theorem light_triple_fork (x : Int) (range : x≤1)
    (five : 135-5-(6+x)≤124) (tetrahedron : x≠1) : x=0 := by omega

def Fork (arc : Nat → Nat → Bool) (u v w : Nat) : Prop :=
  (arc u v=true ∧ arc u w=true) ∨ (arc v u=true ∧ arc v w=true) ∨
  (arc w u=true ∧ arc w v=true)

/-- Four common neighbours cannot realize all the forced local fork signs. -/
theorem no_four_common (arc : Nat → Nat → Bool) (r s : Nat) (w : Fin 4 → Nat)
    (asym : arc r s=true → arc s r=true → False)
    (outer : ∀ i, Fork arc r s (w i))
    (mixR : ∀ i j, i≠j → ¬Fork arc r (w i) (w j))
    (mixS : ∀ i j, i≠j → ¬Fork arc s (w i) (w j))
    (inner : ∀ i j k, i≠j → i≠k → j≠k → Fork arc (w i) (w j) (w k)) : False := by
  let Good (i : Fin 4) := arc (w i) r=true ∧ arc (w i) s=true
  have source (i : Fin 4) (bad : ¬Good i) :
      (arc r s=true ∧ arc r (w i)=true) ∨ (arc s r=true ∧ arc s (w i)=true) := by
    rcases outer i with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (bad h)
  have atLeast (i j : Fin 4) (ij : i≠j) : Good i ∨ Good j := by
    by_cases gi : Good i
    · exact Or.inl gi
    · by_cases gj : Good j
      · exact Or.inr gj
      · rcases source i gi with a | a <;> rcases source j gj with b | b
        · exact False.elim (mixR i j ij (Or.inl ⟨a.2,b.2⟩))
        · exact False.elim (asym a.1 b.1)
        · exact False.elim (asym b.1 a.1)
        · exact False.elim (mixS i j ij (Or.inl ⟨a.2,b.2⟩))
  have quiet (i j : Fin 4) (ij : i≠j) (gi : Good i) : arc (w i) (w j)≠true := by
    intro arcIJ
    exact mixR i j ij (Or.inr (Or.inl ⟨gi.1,arcIJ⟩))
  have badThree (i j k : Fin 4) (ij : i≠j) (ik : i≠k) (jk : j≠k)
      (gi : Good i) (gj : Good j) (gk : Good k) : False := by
    rcases inner i j k ij ik jk with f | f | f
    · exact quiet i j ij gi f.1
    · exact quiet j i (Ne.symm ij) gj f.1
    · exact quiet k i (Ne.symm ik) gk f.1
  by_cases a : Good 0
  · by_cases b : Good 1
    · rcases atLeast 2 3 (by decide) with c | d
      · exact badThree 0 1 2 (by decide) (by decide) (by decide) a b c
      · exact badThree 0 1 3 (by decide) (by decide) (by decide) a b d
    · exact badThree 0 2 3 (by decide) (by decide) (by decide) a
        ((atLeast 1 2 (by decide)).resolve_left b) ((atLeast 1 3 (by decide)).resolve_left b)
  · exact badThree 1 2 3 (by decide) (by decide) (by decide)
      ((atLeast 0 1 (by decide)).resolve_left a) ((atLeast 0 2 (by decide)).resolve_left a)
      ((atLeast 0 3 (by decide)).resolve_left a)

def tally (xs : List Nat) (f : Nat → Nat) : Nat :=
  match xs with
  | [] => 0
  | a::as => f a + tally as f

def chooseTwo : Nat → Nat
  | 0 => 0
  | n+1 => chooseTwo n+n

theorem degree_balance (a b t : Nat) (row : 11+a=15+b+t) : a=4+b+t := by omega

theorem balance_total (xs : List Nat) (a b t : Nat → Nat)
    (row : ∀ i, List.Mem i xs → a i=4+b i+t i) :
    tally xs a=4*xs.length+tally xs b+tally xs t := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have h := row i (List.Mem.head _)
    have rest := ih (fun v hv => row v (List.Mem.tail _ hv))
    change a i+tally xs a=4*(xs.length+1)+(b i+tally xs b)+(t i+tally xs t)
    omega

theorem path_tangent (d : Nat) : 5*d≤chooseTwo d+15 := by
  induction d with
  | zero => decide
  | succ d ih =>
    change 5*(d+1)≤chooseTwo d+d+15
    by_cases h : 5≤d
    · omega
    · have hs : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
      rcases hs with h | h | h | h | h <;> subst d <;> decide

theorem codegree_tangent (k : Nat) : 2*k≤chooseTwo k+3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 2*(k+1)≤chooseTwo k+k+3
    by_cases h : 2≤k
    · omega
    · have hs : k=0 ∨ k=1 := by omega
      rcases hs with h | h <;> subst k <;> decide

theorem sum_tangent (xs : List Nat) (d : Nat → Nat) (a b : Nat)
    (each : ∀ x, a*d x≤chooseTwo (d x)+b) :
    a*tally xs d≤tally xs (fun x => chooseTwo (d x))+b*xs.length := by
  induction xs with
  | nil => simp only [tally,List.length_nil,Nat.mul_zero,Nat.add_zero,Nat.le_refl]
  | cons i xs ih =>
    have h := each i
    change a*(d i+tally xs d)≤chooseTwo (d i)+tally xs (fun x => chooseTwo (d x))+b*(xs.length+1)
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega

theorem heavy_cycle_upper (xs : List Nat) (d : Nat → Nat)
    (cap : ∀ i, List.Mem i xs → d i≤3) :
    tally xs (fun i => chooseTwo (d i))≤3*xs.length := by
  induction xs with
  | nil => change 0≤0; decide
  | cons i xs ih =>
    have small := cap i (List.Mem.head _)
    have h : chooseTwo (d i)≤3 := by
      have hs : d i=0 ∨ d i=1 ∨ d i=2 ∨ d i=3 := by omega
      rcases hs with h | h | h | h <;> rw [h] <;> decide
    have rest := ih (fun v hv => cap v (List.Mem.tail _ hv))
    change chooseTwo (d i)+tally xs (fun v => chooseTwo (d v))≤3*(xs.length+1)
    omega

/-- Standard degree, path and cycle incidence identities are incompatible with the local bounds. -/
theorem cycle_contradiction (vertices nonedges heavy : List Nat)
    (degree heavyDegree exc common : Nat → Nat) (edges cycles : Nat)
    (size : vertices.length=16) (nonedgeCount : nonedges.length+edges=120)
    (balance : ∀ i, List.Mem i vertices → 11+degree i=15+heavyDegree i+exc i)
    (exceptional : tally vertices exc=24)
    (handshake : tally vertices degree=2*edges)
    (heavyHandshake : tally vertices heavyDegree=2*heavy.length)
    (paths : tally vertices (fun i => chooseTwo (degree i))=tally nonedges common)
    (byNonedge : tally nonedges (fun i => chooseTwo (common i))=2*cycles)
    (byHeavy : tally heavy (fun i => chooseTwo (common i))=cycles)
    (heavyCap : ∀ i, List.Mem i heavy → common i≤3) : False := by
  have edgeBalance := balance_total vertices degree heavyDegree exc (fun i hi =>
    degree_balance (degree i) (heavyDegree i) (exc i) (balance i hi))
  have path := sum_tangent vertices degree 5 15 (fun i => path_tangent (degree i))
  have codeg := sum_tangent nonedges common 2 3 (fun i => codegree_tangent (common i))
  have top := heavy_cycle_upper heavy common heavyCap
  omega

end FleetHelpers.SignedSeventeenCycles

#print axioms FleetHelpers.SignedSeventeenCycles.cycle_diagonals
#print axioms FleetHelpers.SignedSeventeenCycles.regular_pair_le_two
#print axioms FleetHelpers.SignedSeventeenCycles.light_triple_fork
#print axioms FleetHelpers.SignedSeventeenCycles.no_four_common
#print axioms FleetHelpers.SignedSeventeenCycles.cycle_contradiction
