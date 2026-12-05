module
prelude
public import FrontierFeasible
public import FrontierCofinal
public import FrontierCachedSearch

@[expose] public section
namespace Erdos41.FrontierMinimax

/-- Binary search on the inclusive interval [low,high]. The fuel is an upper
bound on its width; recursive calls stop as soon as the endpoints coincide. -/
def bisect (accept : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, low, _ => low
  | fuel+1, low, high =>
    if low<high then
      let mid := (low+high)/2
      if accept mid then bisect accept fuel low mid
      else bisect accept fuel (mid+1) high
    else low

private theorem bisect_spec (p : Nat → Bool) (mono : ∀ i j, i≤j → p i=true → p j=true)
    (fuel low high : Nat) (le : low≤high) (enough : high-low≤fuel)
    (below : ∀x, x<low → p x=false) (top : p high=true) :
    p (bisect p fuel low high)=true ∧ ∀x, x<bisect p fuel low high → p x=false := by
  induction fuel generalizing low high with
  | zero =>
    have eq : low=high := by omega
    subst high
    exact ⟨top,below⟩
  | succ k ih =>
    by_cases lt : low<high
    · let mid := (low+high)/2
      have lm : low≤mid := by dsimp [mid]; omega
      have mh : mid<high := by dsimp [mid]; omega
      cases m : p mid with
      | true =>
        simpa [bisect,lt,show p ((low+high)/2)=_ from m,mid] using
          ih low mid lm (by omega) below m
      | false =>
        have before (x : Nat) (h : x<mid+1) : p x=false := by
          cases v : p x with
          | false => rfl
          | true => have := mono x mid (by omega) v; simp_all
        simpa [bisect,lt,show p ((low+high)/2)=_ from m,mid] using
          ih (mid+1) high (by omega) (by omega) before top
    · have eq : low=high := by omega
      subst high
      simpa [bisect] using And.intro top below

def deadline (q p i : Nat) : Nat := p*i^3/q

def accepts (q n p : Nat) : Bool :=
  match n with
  | 0 => true
  | k+1 => !(FrontierCachedSearch.run (deadline q p (k+1)) (deadline q p) k 1 [0])

private theorem raw (q n p : Nat) :
    accepts q n p= !(FrontierCandidates.empty (deadline q p) n 0 []) := by
  cases n with
  | zero => rfl
  | succ k =>
    simp only [accepts]
    rw [FrontierCachedSearch.run_eq (deadline q p (k+1)) (deadline q p) k 1 [0] (by simp)]
    apply congrArg (fun flag : Bool => !flag)
    have eq := FrontierNormalization.empty_iff_zero_seed (deadline q p) k
    cases a : FrontierCandidates.empty (deadline q p) (k+1) 0 [] <;>
      cases b : FrontierCandidates.empty (deadline q p) k 1 [0] <;> simp_all

theorem accepts_iff (q n p : Nat) :
    accepts q n p=true ↔ FrontierIndex.ExistsRow (deadline q p) n := by
  classical
  have negative := FrontierIndex.empty_iff (deadline q p) n
  rw [raw]
  cases h : FrontierCandidates.empty (deadline q p) n 0 [] <;> simp_all

private theorem mono (q n a b : Nat) (le : a≤b) (ha : accepts q n a=true) :
    accepts q n b=true :=
  (accepts_iff _ _ _).mpr (FrontierCofinal.restrict_row _ _ (Nat.le_refl _)
    (fun i => Nat.div_le_div_right (Nat.mul_le_mul_right (i^3) le)) ((accepts_iff _ _ _).mp ha))

/-- First test 0,1,3,7,... and stop upon acceptance or at the proved cap. -/
def bracket (p : Nat → Bool) (upper : Nat) : Nat → Nat → Nat
  | 0, _ => upper
  | fuel+1, probe =>
    if upper≤probe then upper else
      if p probe then probe else bracket p upper fuel (2*probe+1)

private theorem bracket_ok (p : Nat → Bool) (upper fuel probe : Nat) (h : p upper=true) :
    p (bracket p upper fuel probe)=true := by
  induction fuel generalizing probe with
  | zero => exact h
  | succ k ih =>
    by_cases reaches : upper≤probe
    · simp [bracket,reaches,h]
    · cases v : p probe <;> simp [bracket,reaches,v,ih]

/-- The least numerator p for which a B₃ row of length n fits p*i^3/q at
every one-based rank, with an attained finite search bracket. -/
def numerator (q n : Nat) : Nat :=
  let bound := q*3^n
  let upper := bracket (accepts q n) bound bound 0
  bisect (accepts q n) upper 0 upper

theorem optimal (q n : Nat) (hq : 0<q) :
    accepts q n (numerator q n)=true ∧
      ∀p, p<numerator q n → accepts q n p=false := by
  have hit : accepts q n (q*3^n)=true := by
    apply (accepts_iff _ _ _).mpr
    have eq : deadline q (q*3^n)=(fun i => 3^n*i^3) := by
      funext i
      simp [deadline,Nat.mul_assoc,Nat.mul_div_cancel_left _ hq]
    rw [eq]
    exact FrontierFeasible.feasible n
  exact bisect_spec _ (mono q n) _ _ _ (Nat.zero_le _) (by simp) (by simp) (bracket_ok _ _ _ _ hit)

theorem numerator_iff (q n p : Nat) (hq : 0<q) :
    numerator q n≤p ↔ FrontierIndex.ExistsRow (deadline q p) n := by
  rw [← accepts_iff]
  constructor
  · intro h
    exact mono q n _ _ h (optimal q n hq).1
  · intro h
    exact Nat.le_of_not_gt (fun bad => by have no := (optimal q n hq).2 p bad; simp_all)

theorem monotone_rank (q n m : Nat) (hq : 0<q) (le : n≤m) :
    numerator q n≤numerator q m :=
  (numerator_iff _ _ _ hq).mpr (FrontierCofinal.restrict_row _ _ le (fun _ => Nat.le_refl _)
    ((numerator_iff _ _ _ hq).mp (Nat.le_refl _)))

/-- The universal root obstruction holds exactly when the explicit, monotone
finite minimax numerators eventually exceed every fixed integer. -/
theorem eventual_growth_iff :
    (∀ D : Nat, ∃ n : Nat, FrontierCandidates.empty (fun i => D*i^3) n 0 []=true) ↔
      ∀D : Nat, ∃ N : Nat, ∀n, N≤n → D<numerator 1 n := by
  have localIff (D n : Nat) :
      FrontierCandidates.empty (fun i => D*i^3) n 0 []=true ↔ D<numerator 1 n := by
    have eq : deadline 1 D=(fun i => D*i^3) := by funext i; simp [deadline]
    rw [FrontierIndex.empty_iff,← Nat.not_le,← eq]
    exact not_congr (numerator_iff 1 n D (by decide)).symm
  constructor
  · intro all D
    obtain ⟨N,hN⟩ := all D
    exact ⟨N,fun n hn => Nat.lt_of_lt_of_le ((localIff D N).mp hN)
      (monotone_rank 1 N n (by decide) hn)⟩
  · intro all D
    obtain ⟨N,hn⟩ := all D
    exact ⟨N,(localIff D N).mpr (hn N (Nat.le_refl _))⟩

end Erdos41.FrontierMinimax
#print axioms Erdos41.FrontierMinimax.optimal
#print axioms Erdos41.FrontierMinimax.eventual_growth_iff
