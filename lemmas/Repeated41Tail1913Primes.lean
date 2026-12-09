import Repeated41Tail1913Group7
import Repeated41TailRows

namespace Repeated41Tail1913Primes
open Repeated41TailRows Repeated41Tail1913Certificates
set_option maxRecDepth 8192

def numbers : List Nat := [11, 17, 19, 23, 29, 31, 79, 277, 491, 1553, 1931, 2039, 2267, 2531, 4481, 4957, 6317, 7013, 7109, 8539, 11299, 12809, 12953, 13577, 14489, 16063, 19309, 20389, 22159, 22669, 26513, 27953, 44809, 44953, 45337, 45557, 55117, 96377, 132953, 153701, 691241, 903919, 1329529, 1807837, 33584561, 38180969, 94831441, 189662881, 14170964957, 16733127737, 23233706849, 108020109149, 136992911173, 250739578049, 409199473997]

private def CheckedList (xs : List Nat) : Prop := ∀ p ∈ xs, Repeated41Tail1913Lucas.ByDivisors p
private theorem empty : CheckedList [] := by simp [CheckedList]
private theorem extend {p : Nat} {xs : List Nat} (h : Repeated41Tail1913Lucas.ByDivisors p)
    (hxs : CheckedList xs) : CheckedList (p :: xs) := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | ht
  · exact h
  · exact hxs z ht

private theorem primes : CheckedList numbers := (extend cert11 (extend cert17 (extend cert19 (extend cert23 (extend cert29 (extend cert31 (extend cert79 (extend cert277 (extend cert491 (extend cert1553 (extend cert1931 (extend cert2039 (extend cert2267 (extend cert2531 (extend cert4481 (extend cert4957 (extend cert6317 (extend cert7013 (extend cert7109 (extend cert8539 (extend cert11299 (extend cert12809 (extend cert12953 (extend cert13577 (extend cert14489 (extend cert16063 (extend cert19309 (extend cert20389 (extend cert22159 (extend cert22669 (extend cert26513 (extend cert27953 (extend cert44809 (extend cert44953 (extend cert45337 (extend cert45557 (extend cert55117 (extend cert96377 (extend cert132953 (extend cert153701 (extend cert691241 (extend cert903919 (extend cert1329529 (extend cert1807837 (extend cert33584561 (extend cert38180969 (extend cert94831441 (extend cert189662881 (extend cert14170964957 (extend cert16733127737 (extend cert23233706849 (extend cert108020109149 (extend cert136992911173 (extend cert250739578049 (extend cert409199473997 empty)))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem prime_of_mem {p : Nat} (hp : p ∈ numbers) : PrimeDivisors p := primes p hp

end Repeated41Tail1913Primes

#print axioms Repeated41Tail1913Primes.prime_of_mem
