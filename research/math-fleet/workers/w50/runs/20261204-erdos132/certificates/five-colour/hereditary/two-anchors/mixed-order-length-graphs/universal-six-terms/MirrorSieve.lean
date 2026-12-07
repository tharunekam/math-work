import Init

namespace Erdos132.MirrorSieve

structure Row where
  n : Nat
  p : Nat
  g : Nat
deriving DecidableEq, Repr

/-- One split prime and one primitive residue for each possible joint order. -/
def rows : List Row := [⟨6,7,3⟩,⟨12,13,2⟩,⟨18,19,2⟩,⟨24,73,7⟩,⟨30,151,23⟩,⟨36,109,2⟩,⟨42,127,77⟩,⟨60,181,86⟩,⟨84,337,239⟩,⟨90,271,47⟩,⟨120,601,514⟩,⟨126,379,343⟩,⟨150,1051,496⟩,⟨168,2017,1257⟩,⟨180,541,8⟩,⟨210,1471,1309⟩,⟨252,2269,733⟩,⟨420,4621,2564⟩,⟨630,10711,9781⟩,⟨840,14281,2073⟩,⟨1050,26251,19672⟩,⟨1260,35281,21425⟩]

def power (r : Row) (k : Nat) : Nat := (r.g ^ k) % r.p

def exponent (n k : Nat) (bar : Bool) : Nat :=
  if bar then n - k % n else k % n

def value (r : Row) (a : Nat) (bar : Bool) : Nat :=
  let v (k : Nat) := power r (exponent r.n k bar)
  (v a + v (3*a) + 2*r.p - v (2*a) - v (r.n/6)) % r.p

def powerTest (r : Row) (a : Nat) : Bool :=
  ((value r a false) ^ (2*r.n)) % r.p == ((value r a true) ^ (2*r.n)) % r.p

def points (r : Row) : List Nat :=
  (List.range (r.n / 6)).filter (fun a => a != 0 && Nat.gcd a (r.n/6) == 1)

def survivors : List (Nat × Nat) :=
  rows.flatMap (fun r => ((points r).filter (powerTest r)).map (fun a => (r.n,a)))

def moduli : List Nat :=
  (List.range 1261).filter fun n => n != 0 && n%6 == 0 &&
    [1,2,3,4,5,6].any (fun d => (210*d)%n == 0)

def seven : List (Nat × Nat) := [(12,1),(18,1),(18,2),(24,1),(30,2),(30,3),(42,3)]

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem all_joint_orders : moduli = rows.map Row.n := by decide +kernel

theorem number_of_points : (rows.map (fun r => (points r).length)).sum = 419 := by decide +kernel

theorem one_split_prime_each : survivors = seven := by decide +kernel

/-- The proof uses literal powers and ordinary Nat residues, without compiler
reflection; every nontrivial small root order is excluded by the same table. -/
theorem actual_orders : rows.all (fun r =>
    power r r.n == 1 && (List.range (r.n-1)).all (fun j => power r (j+1) != 1)) = true := by
  decide +kernel

#print axioms all_joint_orders
#print axioms number_of_points
#print axioms one_split_prime_each
#print axioms actual_orders

end Erdos132.MirrorSieve
