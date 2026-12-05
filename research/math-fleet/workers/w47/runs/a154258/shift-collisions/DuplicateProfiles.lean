module
prelude
public import SquarePeriod
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
import Init.RCases
import Init.Omega

@[expose] public section
namespace A154258.DuplicateProfiles
open A154258.FiftyCore A154258.SquareProgression

def shift (c k : Nat) := (fibPair (2*k+c)).1 + (fibPair (k+6)).1 ^ 2

def blocked (m x : Nat) (factors : List Nat) : Bool :=
  factors.any fun q => decide (1 < q ∧ q < m ∧ m % q = 0 ∧ x % q = 0 ∧ (q = 2 ∨ x ≠ q))

def badShift (m r d : Nat) (factors : List Nat) :=
  blocked m ((r+m-d%m)%m) factors

theorem residual {m : Nat} (hm : 0 < m) (p d : Nat) :
    p % m = ((p+d)%m + m - d%m)%m := by
  have hd := Nat.le_of_lt (Nat.mod_lt d hm)
  have zero : (d+(m-d%m))%m=0 := by
    rw [← Nat.mod_add_mod d m]
    have eq : d%m+(m-d%m)=m := by omega
    rw [eq, Nat.mod_self]
  rw [Nat.add_sub_assoc hd, Nat.mod_add_mod, Nat.add_assoc,
    ← Nat.add_mod_mod p, zero, Nat.add_zero]

theorem certified_factor {m r d p : Nat} {factors : List Nat}
    (hm : 0 < m) (hp : 2 < p) (total : (p+d)%m = r)
    (evaluation : badShift m r d factors = true) :
    ∃ q, 1 < q ∧ q ∣ p ∧ q ≠ p := by
  have hr := residual hm p d
  rw [total] at hr
  change blocked m ((r+m-d%m)%m) factors = true at evaluation
  rw [← hr] at evaluation
  simp only [blocked, List.any_eq_true, decide_eq_true_eq] at evaluation
  obtain ⟨q,_,large,less,divm,divp,hne⟩ := evaluation
  have hqm := Nat.dvd_of_mod_eq_zero divm
  refine ⟨q,large,Nat.dvd_of_mod_eq_zero (by simpa only [Nat.mod_mod_of_dvd _ hqm] using divp),?_⟩
  intro eq
  rcases hne with two | diff
  · omega
  · exact diff (eq ▸ Nat.mod_eq_of_lt (eq ▸ less))

theorem period_shift {m T : Nat} (ret : residues m T = residues m 0) (c k : Nat) :
    shift c k % m = shift c (k%T) % m := by
  have coordinate (a b : Nat) (h : a%T=b%T) : (fibPair a).1%m=(fibPair b).1%m := by
    have e : residues m a = residues m b := (reduce_period ret a).trans (h ▸ (reduce_period ret b).symm)
    exact congrArg Prod.fst e
  have h₁ : (2*k+c)%T=(2*(k%T)+c)%T := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  have h₂ : (k+6)%T=(k%T+6)%T := by simp only [Nat.add_mod, Nat.mod_mod]
  unfold shift
  rw [Nat.add_mod, Nat.add_mod ((fibPair (2*(k%T)+c)).1), Nat.pow_mod,
    Nat.pow_mod ((fibPair (k%T+6)).1), coordinate _ _ h₁, coordinate _ _ h₂]

theorem period_bad {m T : Nat} (ret : residues m T = residues m 0)
    (r c k : Nat) (factors : List Nat) :
    badShift m r (shift c k) factors = badShift m r (shift c (k%T)) factors := by
  unfold badShift
  rw [period_shift ret c k]

end A154258.DuplicateProfiles
#print axioms A154258.DuplicateProfiles.certified_factor
#print axioms A154258.DuplicateProfiles.period_bad
