module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Dvd
import Init.Omega
import Init.RCases
import Init.ByCases

/-! Finite residue certificates for the least successful restricted offset. -/
public section
namespace SunFiniteOffsetCertificates

/-- The remainders of all coordinate pairs modulo m can be inspected finitely. -/
def Excludes (m r : Nat) : Prop :=
  ∀ a, a < m → ∀ b, b < m → (a^2+b^2)%m ≠ r%m

/-- An inert-prime witness of exact valuation one supplies an entire
finite excluded residue class modulo the prime square. The coordinate
hypothesis is the usual anisotropy of the binary norm modulo that prime. -/
theorem excludes_exact_one {p r : Nat}
    (inert : ∀ a b : Nat, p ∣ a^2+b^2 → p ∣ a ∧ p ∣ b)
    (one : p ∣ r) (two : ¬ p^2 ∣ r) : Excludes (p^2) r := by
  intro a _ b _ eq
  have nest : p ∣ p^2 := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
  have red := congrArg (fun z : Nat => z%p) eq
  simp only [Nat.mod_mod_of_dvd _ nest,Nat.mod_eq_zero_of_dvd one] at red
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := inert a b (Nat.dvd_of_mod_eq_zero red)
  have mult : p^2 ∣ a^2+b^2 := by
    rw [hu,hv,Nat.mul_pow,Nat.mul_pow,←Nat.mul_add]
    exact Nat.dvd_mul_right _ _
  apply two
  exact Nat.dvd_of_mod_eq_zero (eq.symm.trans (Nat.mod_eq_zero_of_dvd mult))

private theorem norm_mod (C x y m : Nat) :
    (C+(x%m)^2+(y%m)^2)%m = (C+x^2+y^2)%m := by
  have add_congr {a b c d : Nat} (h : a%m=b%m) (k : c%m=d%m) : (a+c)%m=(b+d)%m := by
    rw [Nat.add_mod a c,Nat.add_mod b d,h,k]
  exact add_congr (add_congr rfl (by rw [← Nat.pow_mod])) (by rw [← Nat.pow_mod])

private theorem lower_mod {m Q : Nat} (hd : m ∣ Q) (x : Nat) :
    x%Q%m = x%m := Nat.mod_mod_of_dvd _ hd

private theorem poly_mod {m Q : Nat} (hd : m ∣ Q) (C x y k : Nat) :
    (C+(x%Q+Q*k)^2+(y%Q)^2)%m=(C+x^2+y^2)%m := by
  have hz : (Q*k)%m=0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_mul_right Q k))
  have hx : (x%Q+Q*k)%m = x%m := by
    rw [Nat.add_mod,hz,Nat.add_zero,Nat.mod_mod,lower_mod hd]
  rw [←norm_mod C (x%Q+Q*k) (y%Q) m,hx,lower_mod hd,norm_mod]

/-- A certificate has a checked row for each desired smaller offset.
The positive moduli may differ from row to row and need only divide Q. -/
def Covers (allowed : Nat → Prop) (T Q x y : Nat) : Prop :=
  ∀ S, S<T → allowed S → ∃ m, 0<m ∧ m ∣ Q ∧ Excludes m (T-S+x^2+y^2)

/-- Periodically lifting one residue coordinate preserves all exclusions and
the congruence of the represented input modulo eight. -/
theorem periodic {allowed : Nat → Prop} {T Q x y : Nat}
    (eight : 8 ∣ Q) (seed : (T+x^2+y^2)%8=7) (cover : Covers allowed T Q x y)
    (k : Nat) :
    let X := x%Q+Q*k
    let Y := y%Q
    let n := T+X^2+Y^2
    n%8=7 ∧ n-T=X^2+Y^2 ∧
      ∀ S, S<T → allowed S → ∀ a b : Nat, n-S ≠ a^2+b^2 := by
  dsimp only
  refine ⟨(poly_mod eight T x y k).trans seed,by omega,?_⟩
  intro S hS mem a b eq
  obtain ⟨m,hm,hd,obs⟩ := cover S hS mem
  apply obs (a%m) (Nat.mod_lt _ hm) (b%m) (Nat.mod_lt _ hm)
  have hnorm := norm_mod 0 a b m
  simp only [Nat.zero_add] at hnorm
  rw [hnorm,←eq]
  have sub : T+(x%Q+Q*k)^2+(y%Q)^2-S = T-S+(x%Q+Q*k)^2+(y%Q)^2 := by omega
  rw [sub,poly_mod hd]

/-- Any certificate with period Q admits a witness with both free coordinates
below Q. Thus its least represented witness input is at most T+2*(Q-1)^2. -/
theorem bounded {allowed : Nat → Prop} {T Q x y : Nat}
    (positive : 0<Q) (eight : 8 ∣ Q) (seed : (T+x^2+y^2)%8=7)
    (cover : Covers allowed T Q x y) :
    ∃ n a b : Nat, n=T+a^2+b^2 ∧ a<Q ∧ b<Q ∧ n≤T+2*(Q-1)^2 ∧ n%8=7 ∧
      ∀ S, S<T → allowed S → ∀ c d : Nat, n-S≠c^2+d^2 := by
  have obs := periodic eight seed cover 0
  simp only [Nat.mul_zero,Nat.add_zero] at obs
  have ax := Nat.mod_lt x positive
  have ay := Nat.mod_lt y positive
  have sq (u : Nat) (hu : u<Q) : u^2≤(Q-1)^2 :=
    Nat.pow_le_pow_left (by omega) 2
  exact ⟨_,x%Q,y%Q,rfl,ax,ay,by have := sq _ ax; have := sq _ ay; omega,obs.1,obs.2.2⟩

end SunFiniteOffsetCertificates
