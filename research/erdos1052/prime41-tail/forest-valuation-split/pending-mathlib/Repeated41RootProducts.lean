module
prelude
public import Repeated41OrdinaryCover
public import Repeated41FactorizationRoots

@[expose] public section
namespace Repeated41OrdinaryCover

theorem binary_root_product (a : ℕ) (ha : 0 < a) (no25 : ¬ 25 ∣ 2^a+1) :
    (binaryRoots a).prod = 2^a+1 :=
  Repeated41FactorizationCover.binary_product natFactorization a ha no25

theorem repeated_root_product (e : ℕ) : 2*(repeatedRoots e).prod = 41^e+1 :=
  Repeated41FactorizationCover.repeated_product natFactorization e

theorem split_list (L : List ℕ) : L.prod =
    2^(L.count 2)*41^(L.count 41)*(L.filter ordinary).prod :=
  Repeated41RowSplit.split_list L

def twos (p : ℕ) := (p+1).primeFactorsList.count 2
def fortyOnes (p : ℕ) := (p+1).primeFactorsList.count 41

theorem row_product (p : ℕ) :
    p+1 = 2^(twos p)*41^(fortyOnes p)*(children p).prod :=
  (Nat.prod_primeFactorsList (Nat.succ_ne_zero p)).symm.trans (split_list _)

end Repeated41OrdinaryCover
#print axioms Repeated41OrdinaryCover.binary_root_product
#print axioms Repeated41OrdinaryCover.repeated_root_product
#print axioms Repeated41OrdinaryCover.row_product
