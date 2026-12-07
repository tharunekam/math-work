import Init

namespace Erdos132.DenseLineExamples

/-- Integer squared distance in the shifted core 0,...,2M plus the one site above M. -/
def square (M i j : Nat) : Nat :=
  if j = 2*M+1 then ((i-M)+(M-i))^2+M else (j-i)^2

def allEdges (M : Nat) : List Nat :=
  (List.range (2*M+2)).flatMap fun j => (List.range j).map (fun i => square M i j)

def census (M : Nat) : Nat × Nat × Nat :=
  let edges := allEdges M
  let lengths := edges.eraseDups
  let rare := lengths.filter (fun d => edges.count d ≤ 2*M+2)
  (edges.length, lengths.length, rare.length)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first_prime : census 3 = (28,9,9) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first_two_primes : census 15 = (496,44,44) := by decide +kernel

#print axioms Erdos132.DenseLineExamples.first_prime
#print axioms Erdos132.DenseLineExamples.first_two_primes
end Erdos132.DenseLineExamples
