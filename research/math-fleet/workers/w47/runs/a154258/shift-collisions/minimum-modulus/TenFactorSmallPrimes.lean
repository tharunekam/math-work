import TenFactorSmallPrimeCapture000
import TenFactorSmallPrimeCapture001
import TenFactorSmallPrimeCapture002
import TenFactorSmallPrimeCapture003
import TenFactorSmallPrimeCapture004
import TenFactorSmallPrimeCapture005
import TenFactorSmallPrimeCapture006
import TenFactorSmallPrimeCapture007
import TenFactorSmallPrimeCapture008
import TenFactorSmallPrimeCapture009
import TenFactorSmallPrimeCapture010
import TenFactorSmallPrimeCapture011
import TenFactorSmallPrimeCapture012
import TenFactorSmallPrimeCapture013
import TenFactorSmallPrimeCapture014
import TenFactorSmallPrimeCapture015
import TenFactorSmallPrimeCapture016
import TenFactorSmallPrimeCapture017
import TenFactorSmallPrimeCapture018
import TenFactorSmallPrimeCapture019
import TenFactorSmallPrimeCapture020
import TenFactorSmallPrimeCapture021
import TenFactorSmallPrimeCapture022
import TenFactorSmallPrimeCapture023
import TenFactorSmallPrimeCapture024
import TenFactorSmallPrimeCapture025
import TenFactorSmallPrimePilot

namespace A154258.TenFactorSmallPrimes

open TenFactorSampleValues TenFactorCertificate

set_option maxRecDepth 65000
set_option maxHeartbeats 0

def smallPrimes : Finset Nat := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999}

theorem small_primes_complete :
    ∀ prime : Fin 3000, prime.val.Prime → 2 < prime.val →
      prime.val ∈ smallPrimes := by
  decide +kernel

theorem groups_cover :
    smallPrimes ⊆
      ({3} : Finset Nat) ∪
      TenFactorSmallPrimeCapture000.primes ∪
      TenFactorSmallPrimeCapture001.primes ∪
      TenFactorSmallPrimeCapture002.primes ∪
      TenFactorSmallPrimeCapture003.primes ∪
      TenFactorSmallPrimeCapture004.primes ∪
      TenFactorSmallPrimeCapture005.primes ∪
      TenFactorSmallPrimeCapture006.primes ∪
      TenFactorSmallPrimeCapture007.primes ∪
      TenFactorSmallPrimeCapture008.primes ∪
      TenFactorSmallPrimeCapture009.primes ∪
      TenFactorSmallPrimeCapture010.primes ∪
      TenFactorSmallPrimeCapture011.primes ∪
      TenFactorSmallPrimeCapture012.primes ∪
      TenFactorSmallPrimeCapture013.primes ∪
      TenFactorSmallPrimeCapture014.primes ∪
      TenFactorSmallPrimeCapture015.primes ∪
      TenFactorSmallPrimeCapture016.primes ∪
      TenFactorSmallPrimeCapture017.primes ∪
      TenFactorSmallPrimeCapture018.primes ∪
      TenFactorSmallPrimeCapture019.primes ∪
      TenFactorSmallPrimeCapture020.primes ∪
      TenFactorSmallPrimeCapture021.primes ∪
      TenFactorSmallPrimeCapture022.primes ∪
      TenFactorSmallPrimeCapture023.primes ∪
      TenFactorSmallPrimeCapture024.primes ∪
      TenFactorSmallPrimeCapture025.primes := by
  decide +kernel

private theorem three_captured (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % 3 = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (3 : Int) ∧
      (Finset.range 255).filter (fun index => values index % 3 = residue) =
        masks choice := by
  obtain ⟨index, member⟩ := Finset.card_pos.mp (show
    0 < ((Finset.range 255).filter
      (fun index => values index % 3 = residue)).card by omega)
  have same : values index % 3 = residue := (Finset.mem_filter.mp member).2
  obtain ⟨choice, allowed, label, exact_mask⟩ :=
    TenFactorSmallPrimePilot.three_class_captured index
  rw [same] at exact_mask
  exact ⟨choice, allowed, label, exact_mask⟩

/-- Every large class of every odd prime below 3000 uses its original positive profile. -/
theorem captured (prime : Nat) (is_prime : prime.Prime)
    (lower : 2 < prime) (upper : prime < 3000) (residue : Nat)
    (large :
      2 < ((Finset.range 255).filter
        (fun index => values index % prime = residue)).card) :
    ∃ choice ∈ Finset.range 5148, labels choice = (prime : Int) ∧
      (Finset.range 255).filter (fun index => values index % prime = residue) =
        masks choice := by
  have member : prime ∈ smallPrimes :=
    small_primes_complete ⟨prime, upper⟩ is_prime lower
  have grouped := groups_cover member
  simp only [Finset.mem_union, Finset.mem_singleton, or_assoc] at grouped
  rcases grouped with is_three | group000 | group001 | group002 | group003 | group004 | group005 | group006 | group007 | group008 | group009 | group010 | group011 | group012 | group013 | group014 | group015 | group016 | group017 | group018 | group019 | group020 | group021 | group022 | group023 | group024 | group025
  · subst prime
    exact three_captured residue large
  · exact TenFactorSmallPrimeCapture000.captured prime group000 residue large
  · exact TenFactorSmallPrimeCapture001.captured prime group001 residue large
  · exact TenFactorSmallPrimeCapture002.captured prime group002 residue large
  · exact TenFactorSmallPrimeCapture003.captured prime group003 residue large
  · exact TenFactorSmallPrimeCapture004.captured prime group004 residue large
  · exact TenFactorSmallPrimeCapture005.captured prime group005 residue large
  · exact TenFactorSmallPrimeCapture006.captured prime group006 residue large
  · exact TenFactorSmallPrimeCapture007.captured prime group007 residue large
  · exact TenFactorSmallPrimeCapture008.captured prime group008 residue large
  · exact TenFactorSmallPrimeCapture009.captured prime group009 residue large
  · exact TenFactorSmallPrimeCapture010.captured prime group010 residue large
  · exact TenFactorSmallPrimeCapture011.captured prime group011 residue large
  · exact TenFactorSmallPrimeCapture012.captured prime group012 residue large
  · exact TenFactorSmallPrimeCapture013.captured prime group013 residue large
  · exact TenFactorSmallPrimeCapture014.captured prime group014 residue large
  · exact TenFactorSmallPrimeCapture015.captured prime group015 residue large
  · exact TenFactorSmallPrimeCapture016.captured prime group016 residue large
  · exact TenFactorSmallPrimeCapture017.captured prime group017 residue large
  · exact TenFactorSmallPrimeCapture018.captured prime group018 residue large
  · exact TenFactorSmallPrimeCapture019.captured prime group019 residue large
  · exact TenFactorSmallPrimeCapture020.captured prime group020 residue large
  · exact TenFactorSmallPrimeCapture021.captured prime group021 residue large
  · exact TenFactorSmallPrimeCapture022.captured prime group022 residue large
  · exact TenFactorSmallPrimeCapture023.captured prime group023 residue large
  · exact TenFactorSmallPrimeCapture024.captured prime group024 residue large
  · exact TenFactorSmallPrimeCapture025.captured prime group025 residue large

#print axioms small_primes_complete
#print axioms groups_cover
#print axioms captured
end A154258.TenFactorSmallPrimes
