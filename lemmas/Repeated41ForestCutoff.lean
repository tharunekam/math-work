import Repeated41DyadicCutoff
import Repeated41ForestGlobal

/-! Transfer the exact ten-prime bounds through the global supplier partition. -/
namespace Repeated41ForestSplit

/-- A complete supplier forest, the unitary balance, and the ordinary edges on the
ten known primes force a binary valuation at least 3642. The exponent of 41 on
the binary side is at least 674. -/
theorem global_cutoff {P R rootsS rootsT : List Nat} {a e M : Nat}
    {w v : Nat → Nat} {children : Nat → List Nat} {source : Nat → Supplier}
    (globalCover : P.Perm ((rootsS++rootsT)++P.flatMap children))
    (known : P.Perm (core10++R)) (pos : ∀ p ∈ P, 0<p) (maxP : ∀ p ∈ P, p≤M)
    (rows : ∀ p ∈ P, p+1=2^(w p)*41^(v p)*(children p).prod)
    (fromS : ∀ p ∈ rootsS, source p = .binary)
    (fromT : ∀ p ∈ rootsT, source p = .repeated)
    (fromParent : ∀ p ∈ P, ∀ q ∈ children p, source q = .ordinary p ∧ q<p)
    (binRoot : rootsS.prod = 2^a+1) (repRoot : 2*rootsT.prod = 41^e+1)
    (balance : (2^a+1)*(41^e+1)*num P=2^(a+1)*41^e*P.prod)
    (twoOnCore : ∀ p ∈ core10, w p = Repeated41DyadicCutoff.v2 (p+1))
    (five : source 5 = .binary)
    (coreChild : ∀ p ∈ core10, ∀ q ∈ core10, q ∣ p+1 → q ∈ children p)
    (residue : a % 4=2) :
    674 ≤ weight v (P.filter (binarySide M source)) ∧ 3642 ≤ a := by
  let side := binarySide M source
  let D := weight v (P.filter side)
  let b := weight w (P.filter (fun p => !(side p))) + 1
  have side5 : side 5 = true := side_binary five
  have edge (p) (hp : p ∈ core10) (q) (hq : q ∈ core10) (hqp : q ∣ p+1) :
      side p = side q := by
    have pP : p ∈ P := known.mem_iff.mpr (List.mem_append_left _ hp)
    obtain ⟨hs,lt⟩ := fromParent p pP q (coreChild p hp q hq hqp)
    exact (side_ordinary hs lt (maxP p pP)).symm
  obtain ⟨hS,hT⟩ := four_groups side side5 edge
  let a7 := !(side 7)
  let a163 := !(side 163)
  let a3361 := !(side 3361)
  let a8191 := !(side 8191)
  have hL : core10.filter (fun p => !(side p)) = Repeated41DyadicCutoff.left a7 a163 a3361 a8191 := hT
  have hR : core10.filter side = Repeated41DyadicCutoff.right a7 a163 a3361 a8191 := by
    change core10.filter side = [3,5] ++ ordinaryGroups (!(!(side 7))) (!(!(side 163)))
      (!(!(side 3361))) (!(!(side 8191)))
    simpa only [Bool.not_not] using hS
  have bounds := from_global (w := w) globalCover known pos maxP rows fromS fromT fromParent binRoot repRoot balance
  change 41^D * num (core10.filter (fun p => !(side p))) < 2^b * (core10.filter (fun p => !(side p))).prod ∧
    2^b * num (core10.filter side) < 2*41^D * (core10.filter side).prod ∧
    b-1+weight w (core10.filter side) ≤ a at bounds
  have chargeEq : weight w (core10.filter side) = Repeated41DyadicCutoff.bits (core10.filter side) :=
    congrArg List.sum (List.map_congr_left (fun p hp => twoOnCore p (List.mem_filter.mp hp).1))
  rw [chargeEq,hL,hR] at bounds
  exact Repeated41DyadicCutoff.cutoff a7 a163 a3361 a8191 bounds.1 bounds.2.1 bounds.2.2 residue

end Repeated41ForestSplit

#print axioms Repeated41ForestSplit.global_cutoff
