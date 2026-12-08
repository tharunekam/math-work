prelude
import ExtendedSeed53Orders

/-! Public signatures for the 263 exact orders and their odd cofactors. -/
example {d q : Nat} (row : (d,q) ∈ ExtendedSeed53.seeds) (e : Nat) :
    53^e % q = 1 ↔ 524288*d ∣ e := ExtendedSeed53Orders.full_order row e
example {d q : Nat} (row : (d,q) ∈ ExtendedSeed53.seeds) (e : Nat) :
    q ∣ 53^e+1 ↔ e % (524288*d) = 262144*d := ExtendedSeed53Orders.seed_iff_exponent row e
example {d q : Nat} (row : (d,q) ∈ ExtendedSeed53.seeds) (t : Nat) (odd : t%2=1) :
    q ∣ 53^(262144*t)+1 ↔ d∣t := ExtendedSeed53Orders.seed_iff_dvd_cofactor row t odd
#print axioms ExtendedSeed53Orders.full_order
#print axioms ExtendedSeed53Orders.seed_iff_exponent
#print axioms ExtendedSeed53Orders.seed_iff_dvd_cofactor
