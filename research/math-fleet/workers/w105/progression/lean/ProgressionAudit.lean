import ProgressionResult

#print axioms A308734Progression.every_member_represented

example (n : Nat) (hlo : 2^49 ≤ n) (hhi : n < 2^50)
    (hres : n % 81522374472 = 20979465583) :
    ∃ a b c d x y : Nat,
      n = (2^a * 3^b)^2 + (2^c * 5^d)^2 + x^2 + y^2 :=
  A308734Progression.every_member_represented hlo hhi hres
