import W51ForcedSparseCompact

/-! A finite verification criterion indexed only by the driver period and
the number of initially black cells, with no bound on their positions. -/
namespace W51.ForcedSparseCriterion

open W51.ForcedSparseSeed W51.ForcedSparseCompact W51.ForcedWordTree W51.ForcedWordReduction

private theorem earlier (xs : List Nat) (a b : Nat) (le : a≤b) (ord : Ordered b xs) :
    Ordered a xs := by
  cases xs with
  | nil => exact True.intro
  | cons x tail => exact ⟨Nat.le_trans le ord.1,ord.2⟩

private theorem representation (k low b n : Nat) (small : n<2^k) :
    ∃ xs, Ordered low xs ∧ place b xs=b+2^low*n := by
  induction k generalizing low b n with
  | zero =>
    have empty : n=0 := by rw [Nat.pow_zero] at small; omega
    exact ⟨[],True.intro,by change b=b+2^low*n; rw [empty,Nat.mul_zero,Nat.add_zero]⟩
  | succ k ih =>
    let m := n/2
    have less : m<2^k := by
      rw [Nat.pow_succ] at small
      dsimp only [m]
      omega
    have halve : n=2*m+n%2 := (Nat.div_add_mod _ _).symm
    have bit := Nat.mod_lt n (by decide : 0<2)
    have double : 2^(low+1)*m=2^low*(2*m) := by rw [Nat.pow_succ,Nat.mul_assoc]
    by_cases even : n%2=0
    · obtain ⟨xs,ord,eq⟩ := ih (low+1) b m less
      refine ⟨xs,earlier xs low (low+1) (by omega) ord,?_⟩
      rw [eq,double,show n=2*m by omega]
    · obtain ⟨xs,ord,eq⟩ := ih (low+1) (2^low+b) m less
      refine ⟨low::xs,⟨Nat.le_refl _,ord⟩,?_⟩
      change place (2^low+b) xs=b+2^low*n
      rw [eq,double,show n=2*m+1 by omega,Nat.mul_add,Nat.mul_one]
      omega

theorem positions (n : Nat) : ∃ xs, Ordered 0 xs ∧ place 0 xs=n := by
  obtain ⟨xs,ord,eq⟩ := representation n 0 0 n (Nat.lt_two_pow_self (n:=n))
  exact ⟨xs,ord,by simpa only [Nat.pow_zero,Nat.one_mul,Nat.zero_add] using eq⟩

def UniformCertificates : Prop := ∀ p r : Nat, 0<p → ∃ cap, ∀ z, 0<z → z<2^p →
  check p z cap r 0 0=true

/-- Both canonical forced-half hypotheses hold exactly when every
period/weight pair has one common finite certificate, checked uniformly
over all nonwhite drivers and even over arbitrarily distant initial
positions. The quantifier over periods and weights remains essential. -/
theorem both_iff_uniform : H1 ∧ W51.IsolatedDriver.H2 ↔ UniformCertificates := by
  rw [both_iff_arithmetic]
  constructor
  · intro solves p r positive
    let P := fun z cap => 0<z → check p z cap r 0 0=true
    have each (z : Nat) (fit : z<2^p) : ∃ b, ∀ c, b≤c → P z c := by
      by_cases active : 0<z
      · have all : Pointwise p z r 0 0 := by
          intro xs _ _
          obtain ⟨j,on,read⟩ := (W51.ForcedCompanion.separation_iff _ _).mp
            (solves p z (place 0 xs) positive active fit)
          exact ⟨j,on,read⟩
        obtain ⟨b,after⟩ := complete p z r 0 0 all
        exact ⟨b,fun c large _ => after c large⟩
      · exact ⟨0,fun _ _ yes => False.elim (active yes)⟩
    obtain ⟨b,valid⟩ := bounded_family (2^p) P each
    exact ⟨b,fun z active fit => valid b (Nat.le_refl _) z fit active⟩
  · intro cert p z n positive active fit
    obtain ⟨xs,ord,repr⟩ := positions n
    obtain ⟨cap,pass⟩ := cert p xs.length positive
    obtain ⟨t,_,hit⟩ := sound p z cap xs.length 0 0 xs ord (by decide) (Nat.le_refl _) (pass z active fit)
    apply (W51.ForcedCompanion.separation_iff _ _).mpr
    rw [repr] at hit
    exact ⟨t,hit⟩

#print axioms positions
#print axioms both_iff_uniform
end W51.ForcedSparseCriterion
