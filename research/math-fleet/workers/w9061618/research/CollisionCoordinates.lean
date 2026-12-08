prelude
import PrimeCodeSidon
import CollisionWitness

namespace DenseSidon.MixedRadix

/-- The data read by the digits before any collision deletions are made. -/
structure Coordinates where
  q : Nat → Nat
  g : Nat → Nat
  height : Nat → Nat
  digit : Nat → Nat → Nat

def Coordinates.word (F : Coordinates) (p : Nat) :=
  encode (fun j => 4*F.q j) (F.digit p) (F.height p)

def Coordinates.valid (F : Coordinates) (p : Nat) : Prop :=
  block F.q (F.digit p) (F.height p) ∧
    ∀ j, j<F.height p → p%F.q j=F.g j^(F.digit p j)%F.q j

/-- For any carry-free repeated sum, both component heights agree in sorted
order. The full product congruences occur through the shorter height, and the
long labels alone agree in the remaining positions. -/
theorem Coordinates.collision_coordinates (F : Coordinates) (pos : ∀ j, 0<F.q j)
    {a b c d : Nat} (aa : F.valid a) (bb : F.valid b) (cc : F.valid c) (dd : F.valid d)
    (ba : F.height b ≤ F.height a) (dc : F.height d ≤ F.height c)
    (same : F.word a+F.word b=F.word c+F.word d) :
    F.height b=F.height d ∧ F.height a=F.height c ∧
    (∀ r, r∈moduli F.q 0 (F.height b) → (a*b)%r=(c*d)%r) ∧
    (∀ r, r∈moduli F.q (F.height b) (F.height a-F.height b) → c%r=a%r) := by
  let n := max (F.height a) (F.height c)
  have an : F.height a≤n := Nat.le_max_left _ _
  have cn : F.height c≤n := Nat.le_max_right _ _
  have bn := Nat.le_trans ba an
  have dn := Nat.le_trans dc cn
  have pad {p : Nat} (h : F.valid p) (le : F.height p≤n) :
      encode (fun j => 4*F.q j) (F.digit p) n=F.word p :=
    stable_padding _ _ _ _ le h.1.2
  have e : encode (fun j => 4*F.q j) (F.digit b) n+encode (fun j => 4*F.q j) (F.digit a) n=
      encode (fun j => 4*F.q j) (F.digit d) n+encode (fun j => 4*F.q j) (F.digit c) n := by
    rw [pad bb bn,pad aa an,pad dd dn,pad cc cn]
    omega
  obtain ⟨sb,la⟩ := equal_sum_lengths _ _ _ _ _ n _ _ _ _ pos ba dc an cn bb.1 aa.1 dd.1 cc.1 e
  rw [←encode_add,←encode_add] at e
  have digits := digits_unique _ _ _ n (fun j _ => (occupancy bb.1 aa.1 (pos j)).2.2)
    (fun j _ => (occupancy dd.1 cc.1 (pos j)).2.2) e
  refine ⟨sb,la,?_,?_⟩
  · intro r hr
    obtain ⟨j,_,hi,rfl⟩ := index_of_member _ _ _ hr
    have jb : j<F.height b := by omega
    have eq := digits j (by omega)
    exact residue_of_digit_sum (aa.2 j (by omega)) (bb.2 j jb) (cc.2 j (by omega))
      (dd.2 j (by omega)) (by omega)
  · intro r hr
    obtain ⟨j,lo,hi,rfl⟩ := index_of_member _ _ _ hr
    have eq := digits j (by omega)
    have bz := bb.1.2 j lo
    have dz := dd.1.2 j (by omega)
    rw [cc.2 j (by omega),aa.2 j (by omega),show F.digit c j=F.digit a j by omega]

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.Coordinates.collision_coordinates
