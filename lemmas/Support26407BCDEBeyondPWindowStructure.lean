prelude
import Support26407BCDEBeyondPWindowPrimes

namespace Support26407BCDEBeyondPWindowStructure
open Repeated41TailRows Repeated41TailPratt Support26407BCDEBeyondPWindow
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-- These are the finite support conditions of the original Support predicate,
with binary seed fixed to 2. -/
structure Shape (K : List Nat) : Prop where
  distinct : K.Nodup
  ordinary : ∀ t ∈ K, PrimeDivisors t ∧ t ≠ 2 ∧ t ≠ 41
  child : ∀ p ∈ K, ∀ t, PrimeDivisors t → t ≠ 2 → t ≠ 41 → t ∣ p+1 → t ∈ K
  unique : ∀ t ∈ K, ∀ p ∈ K, ∀ q ∈ K, t ∣ p+1 → t ∣ q+1 → p=q
  seedExclusive : ∀ t ∈ K, t ∣ 2^2+1 → ∀ p ∈ K, ¬t ∣ p+1
  binaryCongruence : 2%4=2
  squareFree : ∀ p ∈ K, ∀ t ∈ K, ¬t*t ∣ p+1

private def factors : Nat → List (Nat × Nat)
  | 3 => [(2,2)]
  | 5 => [(2,1),(3,1)]
  | 7 => [(2,3)]
  | 13 => [(2,1),(7,1)]
  | 127 => [(2,7)]
  | 163 => [(2,2),(41,1)]
  | 1303 => [(2,3),(163,1)]
  | 3301 => [(2,1),(13,1),(127,1)]
  | 3361 => [(2,1),(41,2)]
  | 8191 => [(2,13)]
  | 26407 => [(2,3),(3301,1)]
  | 131071 => [(2,17)]
  | 262111 => [(2,5),(8191,1)]
  | 524221 => [(2,1),(262111,1)]
  | 524287 => [(2,19)]
  | 671743 => [(2,14),(41,1)]
  | 4194271 => [(2,5),(131071,1)]
  | 13520383 => [(2,9),(26407,1)]
  | 13676287 => [(2,8),(41,1),(1303,1)]
  | 13770751 => [(2,13),(41,2)]
  | 16777183 => [(2,5),(524287,1)]
  | 90424351 => [(2,5),(41,4)]
  | 108163063 => [(2,3),(13520383,1)]
  | 440532991 => [(2,17),(3361,1)]
  | 1375555903 => [(2,6),(41,1),(524221,1)]
  | 1762653631 => [(2,6),(41,1),(671743,1)]
  | 2147483647 => [(2,31)]
  | 2242911067 => [(2,2),(41,1),(13676287,1)]
  | 2258403163 => [(2,2),(41,1),(13770751,1)]
  | 2751458011 => [(2,2),(41,1),(16777183,1)]
  | 3524263927 => [(2,3),(440532991,1)]
  | 7414796863 => [(2,6),(41,5)]
  | 14101229047 => [(2,3),(1762653631,1)]
  | 46297267711 => [(2,9),(90424351,1)]
  | 92594535421 => [(2,1),(46297267711,1)]
  | 1804423130623 => [(2,9),(3524263927,1)]
  | 4541118036991 => [(2,10),(41,1),(108163063,1)]
  | 7219829272063 => [(2,9),(14101229047,1)]
  | 7540667007253 => [(2,1),(41,2),(2242911067,1)]
  | 9728213485567 => [(2,11),(41,6)]
  | 15185503975423 => [(2,11),(7414796863,1)]
  | 94816798395391 => [(2,10),(41,1),(2258403163,1)]
  | 231034880786431 => [(2,37),(41,2)]
  | 485936091776383 => [(2,7),(41,2),(2258403163,1)]
  | 1309527737575843 => [(2,2),(41,9)]
  | 1442559254970367 => [(2,14),(41,1),(2147483647,1)]
  | 2368107526958191 => [(2,4),(41,3),(2147483647,1)]
  | 3886332705804271 => [(2,4),(41,3),(3524263927,1)]
  | 9893355113517247 => [(2,6),(41,3),(2242911067,1)]
  | 46161896180547583 => [(2,50),(41,1)]
  | 316587363632509951 => [(2,10),(41,1),(7540667007253,1)]
  | 408429310448047423 => [(2,6),(41,3),(92594535421,1)]
  | 2305843009213693951 => [(2,61)]
  | 5363825613110657023 => [(2,14),(41,9)]
  | _ => []

private def factorB (K : List Nat) (p : Nat) :=
  decide (Repeated41Tail1913Lucas.factorProduct (factors p) = p+1) &&
  (factors p).all (fun f => decide (f.1=2 ∨ f.1=41 ∨ f.1∈K))

private theorem child_of_factors {K : List Nat} (pr : Checked K)
    (ok : K.all (factorB K) = true) :
    ∀ p ∈ K, ∀ t, PrimeDivisors t → t ≠ 2 → t ≠ 41 → t ∣ p+1 → t ∈ K := by
  intro p hp t ht h2 h41 hd
  have h := List.all_eq_true.mp ok p hp
  simp only [factorB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have allPrime : ∀ f ∈ factors p, Repeated41Tail1913Lucas.ByDivisors f.1 := by
    intro f hf
    rcases h.2 f hf with heq | heq | hm
    · rw [heq]
      exact Support26407BCDEBeyondPWindowPrimes.primeExceptions 2 (by decide +kernel)
    · rw [heq]
      exact Support26407BCDEBeyondPWindowPrimes.primeExceptions 41 (by decide +kernel)
    · exact pr _ hm
  obtain ⟨f,hf,eq⟩ := Repeated41Tail1913Lucas.factorMember
    Repeated41Tail1913Lucas.naturalFactorRules ht (factors p) allPrime (h.1.symm ▸ hd)
  have cases := h.2 f hf
  rw [eq] at cases
  exact cases.resolve_left h2 |>.resolve_left h41

private def ordinaryB (K : List Nat) := K.all (fun p => decide (p≠2 ∧ p≠41))
private def parent (K : List Nat) (t : Nat) := (K.find? (fun p => decide (t ∣ p+1))).getD 0
private def uniqueB (K : List Nat) := K.all (fun t => K.all
  (fun p => decide (t ∣ p+1 → p = parent K t)))
private def seedB (K : List Nat) := K.all (fun t => K.all
  (fun p => decide (t ∣ 2^2+1 → ¬t ∣ p+1)))
private def squareB (K : List Nat) := K.all (fun p => K.all
  (fun t => decide (¬t*t ∣ p+1)))

private theorem shape {K : List Nat} (nd : K.Nodup) (pr : Checked K)
    (f : K.all (factorB K) = true) (o : ordinaryB K = true) (u : uniqueB K = true)
    (s : seedB K = true) (sq : squareB K = true) : Shape K := by
  simp only [ordinaryB, uniqueB, seedB, squareB, List.all_eq_true, decide_eq_true_eq] at o u s sq
  exact ⟨nd, fun t ht => ⟨pr _ ht, o t ht⟩, child_of_factors pr f,
    fun t ht p hp q hq hd he => (u t ht p hp hd).trans (u t ht q hq he).symm,
    fun t ht hd p hp => s t ht p hp hd, by decide +kernel, sq⟩

theorem shapeA : Shape setA :=
  shape branchA.1 Support26407BCDEBeyondPWindowPrimes.primeA
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem shapeB : Shape setB :=
  shape branchB.1 Support26407BCDEBeyondPWindowPrimes.primeB
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

#print axioms shapeA
#print axioms shapeB
end Support26407BCDEBeyondPWindowStructure
