module
public import NativeRegisteredOrbit

@[expose] public section
namespace OMA.R_oeis_a401119_R1_H4_R1
open Classical Polynomial OMA.S_oeis_a401119
open scoped Polynomial BigOperators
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
end OMA.R_oeis_a401119_R1_H4_R1

namespace OMA.R_oeis_a401119_R1_H4_R1_H2_R1

open Classical Polynomial OMA.S_oeis_a401119
open scoped Polynomial BigOperators

/-- A single cyclic interval of ones in a unit exponent or its reciprocal
has only the inverse Frobenius orbit at the exact four-fibre degree threshold. -/
def H1 : Prop := ∀ n k d j : ℕ, 2≤n → Even n → 1≤k → k<n → j<n →
    d ∈ Finset.Icc 1 (2^n-2) → Nat.gcd d (2^n-1)=1 →
    (d = (2^j*(2^k-1))%(2^n-1) ∨ (d*(2^k-1))%(2^n-1)=2^j) →
    let V : (ZMod 2)[X] := X^(2^n)-X
    let bd := fun (d B : ℕ) => ∀ h : (ZMod 2)[X], h.Monic → Irreducible h → h ∣ V →
      (EuclideanDomain.gcd V (h.comp ((X+1)^d+X^d))).natDegree ≤ h.natDegree*B
    bd d 4 → ¬ bd d 3 → orbit n d=orbit n (2^n-2)

/-- For a unit outside the listed families whose cyclic exponent and reciprocal
both have separated runs, exhibit an output irreducible with at least six
preimages per conjugate whenever a fibre reaches four. -/
def H2 : Prop := ∀ n : ℕ, 12≤n → Even n →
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
      ¬ (∃ k j : ℕ, 1≤k ∧ k<n ∧ j<n ∧ (d = (2^j*(2^k-1))%(2^n-1) ∨ (d*(2^k-1))%(2^n-1)=2^j)) →
      ¬ bd d 3 → ∃ h : (ZMod 2)[X], h.Monic ∧ Irreducible h ∧ h ∣ V ∧
        0<h.natDegree ∧ 6*h.natDegree ≤ (EuclideanDomain.gcd V (h.comp ((X+1)^d+X^d))).natDegree

theorem main : H1 → H2 → OMA.R_oeis_a401119_R1_H4_R1.H2 := by
  intro h1 h2 n hn he
  classical
  change ∀ d ∈ Finset.Icc 1 (2^n-2), _
  intro d hdr hu hs hthree hfour
  by_cases run : ∃ k j : ℕ, 1≤k ∧ k<n ∧ j<n ∧ (d = (2^j*(2^k-1))%(2^n-1) ∨ (d*(2^k-1))%(2^n-1)=2^j)
  · obtain ⟨k,j,hk,hkn,hj,hrot⟩ := run
    have hinv := h1 n k d j (by omega) he hk hkn hj hdr hu hrot hfour hthree
    apply hs
    rw [hinv]
    split_ifs <;> simp
  · obtain ⟨h,hm,hi,hv,hpos,hbig⟩ := h2 n hn he d hdr hu hs run hthree
    have hsmall := hfour h hm hi hv
    omega

end OMA.R_oeis_a401119_R1_H4_R1_H2_R1

#print axioms OMA.R_oeis_a401119_R1_H4_R1_H2_R1.main
