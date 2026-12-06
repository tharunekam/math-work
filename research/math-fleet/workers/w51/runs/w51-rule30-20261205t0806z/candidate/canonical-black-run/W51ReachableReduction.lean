import FormalConjectures.Other.Rule30
import W51ForcedWordReduction
import W51WallControlledPairs
import W51WallGridCertificate

/-! Hee-San's R2 reduces the singleton center to all finitely supported
western halves. Here the finite seeds are further restricted to the
whole-row cover reachable from a single black western cell. The
nonconstant-tail argument and moving edge follow desenyon's R1 and
Hee-San's R2. The first eastern neighbor is monotone under a white
center, so its eventual value suffices for the white-tail case. -/
namespace W51.ReachableReduction

open Rule30 W51.ForcedHalf W51.ForcedPacked W51.ForcedWordReduction

def west (t j : Nat) := state t (-((j : Int)+1))

private theorem tick (t : Nat) (i : Int) :
    state (t+1) i=xor (state t (i-1)) (state t i || state t (i+1)) := rfl

private theorem outside (t : Nat) (i : Int) (h : i < -(t : Int)) : state t i=false := by
  induction t generalizing i with
  | zero => simp [show i≠0 by omega]
  | succ t ih => rw [tick,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]; rfl

private theorem leftmost (t : Nat) : state t (-(t : Int))=true := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [tick,outside t _ (by omega),outside t _ (by omega),
      show -(↑(t+1) : Int)+1 = -(t : Int) by omega,ih]
    rfl

private theorem evolves (T : Nat) :
    Evolves (fun t => centerColumn (T+t)) (fun t j => west (T+t) j) := by
  constructor
  · intro t
    dsimp only [west,centerColumn]
    rw [← Nat.add_assoc,tick]
    norm_num
  · intro t j
    dsimp only [west]
    rw [← Nat.add_assoc,tick]
    congr 2

theorem physical_seed (t j : Nat) : west t j=cells centerColumn 0 t j := by
  have init (i : Nat) : west 0 i=(0 : Nat).testBit i := by
    simp [west,show -((i : Int)+1) ≠ 0 by omega]
  have ev : Evolves centerColumn west := by simpa only [Nat.zero_add] using evolves 0
  exact from_initial centerColumn west 0 ev init t j

private theorem white_gate (a b : Bool) (h : false=xor a (false || b)) : a=b := by
  cases a <;> cases b <;> first | rfl | contradiction

/-- The proof uses only eventual constancy of the first eastern cell
behind a white center, together with the moving western edge. -/
theorem no_white_tail (T : Nat) (white : ∀ t, T≤t → centerColumn t=false) : False := by
  have stays (u : Nat) (hu : T≤u) (on : state u 1=true) : state (u+1) 1=true := by
    change xor (state u 0) (state u 1 || state u 2)=true
    rw [show state u 0=false from white u hu,on] <;> rfl
  obtain ⟨M,hm,v,stable⟩ : ∃ M, T≤M ∧ ∃ v : Bool, ∀ t : Nat, state (M+t) 1=v := by
    by_cases active : ∃ u, T≤u ∧ state u 1=true
    · obtain ⟨u,hu,on⟩ := active
      refine ⟨u,hu,true,?_⟩
      intro t
      induction t with
      | zero => exact on
      | succ t ih => exact stays (u+t) (by omega) ih
    · refine ⟨T,Nat.le_refl _,false,?_⟩
      intro t
      cases h : state (T+t) 1 with
      | false => rfl
      | true => exact False.elim (active ⟨T+t,by omega,h⟩)
  have edge (t : Nat) : west (M+t) 0=v := by
    have e : state (M+t+1) 0=xor (west (M+t) 0) (state (M+t) 0 || state (M+t) 1) := tick _ _
    rw [show state (M+t+1) 0=false from white _ (by omega),
      show state (M+t) 0=false from white _ (by omega),stable] at e
    exact white_gate _ _ e
  have evolution (a : Nat) (ha : T≤a) :
      Evolves (fun _ => false) (fun t j => west (a+t) j) := by
    have e := evolves a
    have h : (fun t : Nat => centerColumn (a+t))=(fun _ => false) := by
      funext t; exact white _ (by omega)
    rw [h] at e
    exact e
  have diff : west M M≠west (M+1) M := by
    change state M (-((M : Int)+1))≠state (M+1) (-((M : Int)+1))
    rw [outside M _ (by omega),show -((M : Int)+1) = -((M+1 : Nat) : Int) by omega,leftmost]
    decide
  obtain ⟨d,_,first⟩ := first_of_mismatch (west M) (west (M+1)) M diff
  have n := (first_observation (evolution M hm) (evolution (M+1) (by omega)) d 0 first).2
  apply n
  change west (M+(0+d)) 0=west (M+1+(0+d)) 0
  rw [Nat.zero_add,show M+1+d=M+(d+1) by omega,edge,edge]

/-- Arithmetic separation restricted to a prescribed finite list of
possible western seeds at each strictly positive preperiod. -/
def OnCover (L : Nat → List Nat) : Prop :=
  ∀ N x : Nat, x∈L N → ∀ p z : Nat, 0<p → 0<z → z<2^p →
    ∃ t, rows (digit p z) x t ≠ W51.ForcedCompanion.companion (digit p z) x t

def ReachableArithmetic := OnCover (fun N => W51.WallControlledPairs.cover N (.black 1))

theorem western_in_cover (N : Nat) :
    rows centerColumn 0 (N+1)∈W51.WallControlledPairs.cover N (.black 1) := by
  rw [W51.WallControlledRows.shift]
  exact W51.WallControlledPairs.complete (fun t => centerColumn (t+1)) 1 N (.black 1)
    (by decide) rfl

/-- It suffices to establish the arithmetic discrepancy on the reachable
cover at every width and every nonzero periodic word. -/
theorem root_of_cover (L : Nat → List Nat) (contain : ∀ N, rows centerColumn 0 (N+1)∈L N) :
    OnCover L → type_of% @Rule30.centerColumn_not_eventually_periodic := by
  intro arithmetic
  rintro ⟨p,pos,N,period⟩
  let T := N+1
  let w := fun t => centerColumn (T+t)
  let x := rows centerColumn 0 T
  have clock (t : Nat) : w (t+p)=w t := by
    change centerColumn (T+(t+p))=centerColumn (T+t)
    rw [← Nat.add_assoc]
    exact period _ (by dsimp only [T]; omega)
  have black : ∃ t, w t=true := by
    by_contra none
    apply no_white_tail T
    intro a ha
    cases val : centerColumn a with
    | false => rfl
    | true =>
      apply False.elim
      apply none
      refine ⟨a-T,?_⟩
      change centerColumn (T+(a-T))=true
      rwa [show T+(a-T)=a by omega]
  obtain ⟨z,hz,size,zw⟩ := encoded_nonwhite w p pos clock black
  have separated := arithmetic N x (contain N) p z pos hz size
  rw [zw] at separated
  obtain ⟨t,on,equal⟩ := (W51.ForcedCompanion.separation_iff w x).mp separated
  have init (j : Nat) : west (T+0) j=x.testBit j := physical_seed T j
  have real := from_initial w (fun t j => west (T+t) j) x (evolves T) init t 0
  have update : w (t+1)=xor (west (T+t) 0) (w t || state (T+t) 1) := tick _ _
  rw [on,real,equal] at update
  cases h : w (t+1) <;> simp [h] at update

theorem root_of_reachable : ReachableArithmetic → type_of% @Rule30.centerColumn_not_eventually_periodic :=
  root_of_cover _ western_in_cover

theorem western_in_grid (N : Nat) :
    rows centerColumn 0 (N+1)∈W51.WallGrid.cover N 0 2 ∧
      (W51.WallGrid.cover N 0 2).length*16^N≤20*21^N := by
  rw [W51.WallControlledRows.shift]
  exact W51.WallGridCertificate.black_seed (fun t => centerColumn (t+1)) N

theorem root_of_grid :
    OnCover (fun N => W51.WallGrid.cover N 0 2) → type_of% @Rule30.centerColumn_not_eventually_periodic :=
  root_of_cover _ (fun N => (western_in_grid N).1)

#print axioms physical_seed
#print axioms no_white_tail
#print axioms western_in_cover
#print axioms root_of_reachable
#print axioms root_of_cover
#print axioms western_in_grid
#print axioms root_of_grid
end W51.ReachableReduction
