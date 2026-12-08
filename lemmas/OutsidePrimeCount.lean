import OutsidePrimeBinary
import OutsidePrimeSelection
import Mathlib.Data.Fintype.Card

namespace OutsidePrimeCount

open OutsidePrimeBalance OutsidePrimeBinary OutsidePrimeSelection

/-- Count two disjoint injective images in U together with a finite exceptional set. -/
theorem two_families (D U E : Finset ℕ) (Q S : ↥D → ℕ)
    (qinj : Function.Injective Q) (sinj : Function.Injective S)
    (qu : ∀ i, Q i ∈ U) (su : ∀ i, S i ∈ U) (eu : E ⊆ U)
    (qs : ∀ i j, Q i ≠ S j) (qe : ∀ i, Q i ∉ E) (se : ∀ i, S i ∉ E) :
    2*D.card + E.card ≤ U.card := by
  classical
  let A := Finset.univ.image Q
  let B := Finset.univ.image S
  have ma {x : ℕ} (hx : x ∈ A) : ∃ i, Q i = x := by simpa [A] using hx
  have mb {x : ℕ} (hx : x ∈ B) : ∃ i, S i = x := by simpa [B] using hx
  have ab : Disjoint A B := Finset.disjoint_left.mpr (by
    intro x ax bx
    obtain ⟨i,rfl⟩ := ma ax
    obtain ⟨j,hj⟩ := mb bx
    exact qs i j hj.symm)
  have fe : Disjoint (A∪B) E := Finset.disjoint_left.mpr (by
    intro x hx ex
    rcases Finset.mem_union.mp hx with a|b
    · obtain ⟨i,rfl⟩ := ma a; exact qe i ex
    · obtain ⟨j,rfl⟩ := mb b; exact se j ex)
  have sub : A∪B∪E ⊆ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with ab|e
    · rcases Finset.mem_union.mp ab with a|b
      · obtain ⟨i,rfl⟩ := ma a; exact qu i
      · obtain ⟨j,rfl⟩ := mb b; exact su j
    · exact eu e
  have count := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint fe,Finset.card_union_of_disjoint ab] at count
  have ac : A.card = D.card := by simpa [A] using Finset.card_image_of_injective Finset.univ qinj
  have bc : B.card = D.card := by simpa [B] using Finset.card_image_of_injective Finset.univ sinj
  omega

/-- Once each divisor yields a suitable prime divisor of the odd 53 component,
the original balance and uniqueness assumptions give the full outside-prime count.
The extra binary prime is produced internally. -/
theorem of_carriers {n R x t : ℕ} (hn : n ≠ 0) (balance : Balance n) (unique : Unique53 n)
    (am : n.factorization 2 % 4 = 2) (oddR : R%2 = 1) (rDvd : R ∣ n)
    (rc : R ∣ component n 53) (square : R ∣ x^2+1)
    (Q : ↥t.divisors → ℕ) (inj : Function.Injective Q)
    (carriers : ∀ i, (Q i).Prime ∧ Q i ∣ R ∧ ∀ j : ℕ, (Q i+1)/2 ≠ 53^j) :
    2*t.divisors.card+4 ≤ (oddFactors n).card ∧ (oddFactors n).card ≤ n.factorization 2 := by
  classical
  obtain ⟨m3,m5⟩ := small_primes hn balance unique am
  have m53 := repeat_mem hn unique
  obtain ⟨o3,o5,o53⟩ := three_outside hn balance unique am
  obtain ⟨b,bm,bd,b2,b3,b5,b53,bout⟩ := extra_binary_prime hn balance unique am
  let B := component n 2
  let E : Finset ℕ := {3,5,53,b}
  have supply : Supply n R B (· ∈ n.primeFactors) (component n) := by
    refine ⟨pair_dvd balance,fun {s} ps s2 s53 sq => s53 ((unique s).mp ⟨ps,s2,sq⟩),
      binary_mem hn am,m5,m53,rc,dvd_rfl,five_in_binary am,?_⟩
    rw [ordinary_eq hn unique m5 (by decide) (by decide)]
    decide
  have hq (i) : Q i ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨(carriers i).1,(carriers i).2.1.trans rDvd,hn⟩
  have q2 (i) : Q i ≠ 2 := by
    intro h
    have two := h ▸ (carriers i).2.1
    omega
  have hc (i) : Carrier (· ∈ n.primeFactors) (component n) (Q i) := by
    obtain ⟨hp,dr,np⟩ := carriers i
    have q53 : Q i ≠ 53 := fun he => o53 ((he ▸ dr).trans rc)
    apply carrier_of_prime hp oddR dr square (fun hd => o5 (hd.trans rc))
      (fun hd => o53 (hd.trans rc)) (hq i) _ np
    rw [ordinary_eq hn unique (hq i) (q2 i) q53]
  obtain ⟨S,si,sp⟩ := choose_injective supply Q inj hc
  have Eall : E ⊆ oddFactors n := by
    intro p hp
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact Finset.mem_erase.mpr ⟨by decide,m3⟩
    · exact Finset.mem_erase.mpr ⟨by decide,m5⟩
    · exact Finset.mem_erase.mpr ⟨by decide,m53⟩
    · exact Finset.mem_erase.mpr ⟨b2,bm⟩
  have avoidQ (i) : Q i ∉ E := by
    intro he
    have h := (carriers i).2.1.trans rc
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with he|he|he|he
    · exact o3 (he ▸ h)
    · exact o5 (he ▸ h)
    · exact o53 (he ▸ h)
    · exact bout (he ▸ h)
  have avoidS (i) : S i ∉ E := by
    intro he
    simp only [E,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with he|he|he|he
    · exact (sp i).neThree he
    · exact (sp i).neFive he
    · exact (sp i).neRepeated he
    · exact (sp i).notB (he ▸ bd)
  have cnt := two_families t.divisors (oddFactors n) E Q S inj si
    (fun i => Finset.mem_erase.mpr ⟨q2 i,hq i⟩)
    (fun i => Finset.mem_erase.mpr ⟨fun he => by have o := (sp i).odd; rw [he] at o; exact (by decide : ¬Odd 2) o,
       Nat.mem_primeFactors.mpr ⟨(sp i).prime,(sp i).inN,hn⟩⟩) Eall
    (fun i j he => (sp j).notR (he ▸ (carriers i).2.1)) avoidQ avoidS
  have Ecard : E.card = 4 := by
    have bne3 := Ne.symm b3
    have bne5 := Ne.symm b5
    have bne53 := Ne.symm b53
    simp [E,bne3,bne5,bne53]
  exact ⟨Ecard ▸ cnt,odd_count_le_binary hn balance unique m3⟩

end OutsidePrimeCount
