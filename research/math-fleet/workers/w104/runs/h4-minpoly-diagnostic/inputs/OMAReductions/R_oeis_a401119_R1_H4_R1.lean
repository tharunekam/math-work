import OMAReductions.R_oeis_a401119_R1

namespace OMA.R_oeis_a401119_R1_H4_R1

open Classical Polynomial OMA.S_oeis_a401119
open scoped Polynomial BigOperators

/-- For every exponent, transport both derivative moment vanishing and
four-attainment to gcd degree inequalities over the binary ground field. -/
def H1 : Prop := ∀ n d : ℕ, n ≠ 0 →
    letI : Fintype (GaloisField 2 n) := Fintype.ofFinite _
    let V : (ZMod 2)[X] := X^(2^n)-X
    let bd := fun (d B : ℕ) => ∀ h : (ZMod 2)[X], h.Monic → Irreducible h → h ∣ V →
      (EuclideanDomain.gcd V (h.comp ((X+1)^d+X^d))).natDegree ≤ h.natDegree*B
    ((∀ a : GaloisField 2 n, a ≠ 0 → (let m : GaloisField 2 n → ℤ := fun b => (Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b} : ℤ);
        (∑ b, (m b)^3) + 8*(∑ b, m b) = 6*(∑ b, (m b)^2))) ↔ bd d 4) ∧
    ((∃ a : GaloisField 2 n, a ≠ 0 ∧ ∃ b : GaloisField 2 n,
      4 ≤ Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b}) ↔ ¬ bd d 3)

/-- A purely arithmetic obstruction for the nonstandard eligible exponents. -/
def H2 : Prop := ∀ n : ℕ, 12 ≤ n → Even n →
    let inv := fun d : ℕ => ((d : ZMod (2^n-1))⁻¹).val
    let I := (Finset.range n).filter (fun k => Nat.gcd n k=2)
    let G := I.image (fun k => orbit n (2^k+1))
    let T := I.image (fun k => orbit n (2^(2*k)-2^k+1))
    let b := 2^(2*(n/4))+2^(n/4)+1
    let S : Finset (Finset ℕ) := if n%4=2 then
        insert (orbit n (2^n-2)) ((G ∪ G.image (fun s => s.image inv)) ∪ (T ∪ T.image (fun s => s.image inv)))
      else if n%8=4 then {orbit n b, orbit n (inv b), orbit n (2^n-2)} else {orbit n (2^n-2)}
    let V : (ZMod 2)[X] := X^(2^n)-X
    let bd := fun (d B : ℕ) => ∀ h : (ZMod 2)[X], h.Monic → Irreducible h → h ∣ V →
      (EuclideanDomain.gcd V (h.comp ((X+1)^d+X^d))).natDegree ≤ h.natDegree*B
    ∀ d ∈ Finset.Icc 1 (2^n-2), Nat.gcd d (2^n-1)=1 → orbit n d ∉ S →
      ¬ bd d 3 → ¬ bd d 4

theorem main : H1 → H2 → OMA.R_oeis_a401119_R1.H4 := by
  intro h1 h2 n hn he
  classical
  letI : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  change ∀ d ∈ Finset.Icc 1 (2^n-2), _
  intro d hdr hu hs hfour
  have bridge := h1 n d (by omega)
  have bad := h2 n hn he d hdr hu hs (bridge.2.mp hfour)
  by_contra hnone
  apply bad
  apply bridge.1.mp
  intro a ha
  by_contra hfail
  exact hnone ⟨a, ha, hfail⟩

end OMA.R_oeis_a401119_R1_H4_R1
