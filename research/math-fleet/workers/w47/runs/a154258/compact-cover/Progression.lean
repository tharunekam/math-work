module

public import PrimeCharacter
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
namespace A154258.Compact

open scoped BigOperators Function

theorem align_config {D : Finset (Nat × Nat)} {k : Nat} (cfg : PrimeConfig k D) :
    ∃ z M : Nat, Odd M ∧ 0 < M ∧ ∀ a ∈ D, a.1 ∣ M ∧ z ≡ a.2 [MOD a.1] := by
  classical
  let M := ∏ a ∈ D, a.1
  let z := Nat.chineseRemainderOfFinset Prod.snd Prod.fst D
    (fun a ha => (cfg.2.1 a ha).1.ne_zero)
    (fun a ha b hb h => (Nat.coprime_primes (cfg.2.1 a ha).1 (cfg.2.1 b hb).1).mpr
      (fun e => h (cfg.2.2 a ha b hb e)))
  have oddM : Odd M := by
    have prododd (E : Finset (Nat × Nat)) (ho : ∀ a ∈ E, Odd a.1) :
        Odd (∏ a ∈ E, a.1) := by
      induction E using Finset.induction_on with
      | empty => simp
      | @insert b E hb ih =>
        rw [Finset.prod_insert hb]
        exact (ho b (Finset.mem_insert_self ..)).mul
          (ih (fun a ha => ho a (Finset.mem_insert_of_mem ha)))
    exact prododd D (fun a ha => (cfg.2.1 a ha).2)
  have pos : 0 < M := by obtain ⟨j,hj⟩ := oddM; omega
  exact ⟨z.val,M,oddM,pos,fun a ha => ⟨Finset.dvd_prod_of_mem Prod.fst ha,z.property a ha⟩⟩

/-- A fixed full prime-class cover gives a divisor cover on an entire progression.
Its odd period allows inputs of either specified parity arbitrarily far along it. -/
theorem progression_of_prime_cover (k : Nat) (S : Set Nat)
    {D : Finset (Nat × Nat)} (cfg : PrimeConfig k D) (cover : Covers Hits D S) :
    ∃ P : Finset Nat, P.card ≤ k ∧ (∀ p ∈ P, p.Prime ∧ Odd p) ∧
    ∃ z M : Nat, Odd M ∧ 0 < M ∧
      ∀ t : Nat, ∀ x ∈ S, x ≤ z + M*t → ∃ p ∈ P, p ∣ (z + M*t) - x := by
  classical
  obtain ⟨z,M,oddM,pos,align⟩ := align_config cfg
  refine ⟨D.image Prod.fst,le_trans Finset.card_image_le cfg.1,?_,z,M,oddM,pos,?_⟩
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    exact cfg.2.1 a ha
  · intro t x hx small
    obtain ⟨a,ha,hit⟩ := cover x hx
    have hm : a.1 ∣ M := (align a ha).1
    have ht : a.1 ∣ M*t := dvd_mul_of_dvd_left hm t
    have hz : z ≡ a.2 [MOD a.1] := (align a ha).2
    have hxz : x ≡ z [MOD a.1] := by
      change x % a.1 = z % a.1
      exact hit.2.trans (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hit.2 ▸ Nat.mod_lt x hit.1)] using hz.symm)
    have eqn : z + M*t ≡ z + 0 [MOD a.1] :=
      (Nat.ModEq.refl _).add ht.modEq_zero_nat
    exact ⟨a.1,Finset.mem_image_of_mem _ ha,
      (Nat.modEq_iff_dvd' small).mp (hxz.trans (by simpa using eqn.symm))⟩

/-- An arbitrarily large divisor-coverable input of a prescribed parity exists
exactly when the infinite set of shifts has a full bounded prime-class cover. -/
theorem frequently_covered_iff (k ε : Nat) (he : ε < 2) (S : Set Nat) :
    (∀ N, ∃ n ≥ N, n % 2 = ε ∧ ∃ P : Finset Nat,
      P.card ≤ k ∧ (∀ p ∈ P, p.Prime ∧ Odd p) ∧
      ∀ x ∈ S, x + 3 ≤ n → ∃ p ∈ P, p ∣ n - x) ↔
    (∃ D, PrimeConfig k D ∧ Covers Hits D S) := by
  constructor
  · intro frequent
    by_contra none
    obtain ⟨W,sub,N,hN⟩ := eventual_no_divisor_cover k S none
    obtain ⟨n,hn,_,P,hc,hp,hall⟩ := frequent N
    obtain ⟨x,hx,hsmall,miss⟩ := hN n hn P hc hp
    obtain ⟨p,mem,hdiv⟩ := hall x (sub hx) hsmall
    exact miss p mem hdiv
  · rintro ⟨D,cfg,cover⟩ N
    obtain ⟨P,hk,hp,z,M,hodd,hm,all⟩ := progression_of_prime_cover k S cfg cover
    have low : N ≤ M*N := by simpa using Nat.mul_le_mul_right N hm
    obtain ⟨j,hj⟩ := hodd
    have pick : ∃ t, N ≤ z + M*t ∧ (z + M*t) % 2 = ε := by
      by_cases h : (z + M*N)%2 = ε
      · exact ⟨N,by omega,h⟩
      · refine ⟨N+1,?_,?_⟩ <;> rw [Nat.mul_add, Nat.mul_one] <;> omega
    obtain ⟨t,large,parity⟩ := pick
    exact ⟨z+M*t,large,parity,P,hk,hp,fun x hx h => all t x hx (by omega)⟩

end A154258.Compact

#print axioms A154258.Compact.progression_of_prime_cover
#print axioms A154258.Compact.frequently_covered_iff
