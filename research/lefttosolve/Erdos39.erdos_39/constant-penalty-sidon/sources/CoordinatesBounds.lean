prelude
import CollisionCoordinates
import CodeCounting
import DyadicPrimeSupply

namespace DenseSidon.MixedRadix

theorem Coordinates.word_positive (F : Coordinates) {p : Nat}
    (ok : F.valid p) (positive : 0<F.height p) : 0<F.word p := by
  have d := (ok.1.1 0 positive).1
  unfold Coordinates.word
  cases eq : F.height p with
  | zero => omega
  | succ n => simp only [encode]; omega

theorem Coordinates.word_below (F : Coordinates) (grow : ∀ j,2^(2*j+1)<F.q j)
    (upper : ∀ j,F.q j≤2^(2*j+2)) {p k : Nat} (ok : F.valid p) (le : F.height p≤k) :
    F.word p < stageCutoff k := by
  have small (j : Nat) : F.digit p j<4*F.q j := by
    have pos := Nat.lt_trans (Nat.pow_pos (by decide : 0<2)) (grow j)
    have := (occupancy ok.1 ok.1 pos).2.2
    omega
  have cap : F.word p<2^(F.height p*F.height p+3*F.height p) := by
    simpa [Coordinates.word] using encode_capacity F.q (F.digit p) upper small 0 (F.height p)
  have s := Nat.mul_le_mul le le
  exact Nat.lt_of_lt_of_le cap (Nat.pow_le_pow_right (by decide) (by omega))

/-- The product of active, pairwise coprime moduli separates all labels below it. -/
theorem Coordinates.word_injective_of_mass (F : Coordinates) (pos : ∀ j, 0 < F.q j)
    (cop : ∀ i j,j<i → Nat.Coprime (F.q i) (F.q j)) {p r : Nat}
    (pp : F.valid p) (rr : F.valid r)
    (ps : p < (moduli F.q 0 (F.height p)).prod)
    (rs : r < (moduli F.q 0 (F.height r)).prod)
    (same : F.word p=F.word r) : p=r := by
  have coll := F.collision_coordinates pos pp pp rr rr (Nat.le_refl _) (Nat.le_refl _) (by rw [same])
  have ht := coll.1
  have eq : encode (fun j => 4*F.q j) (F.digit p) (F.height p) =
      encode (fun j => 4*F.q j) (F.digit r) (F.height p) := by
    simpa only [Coordinates.word,←ht] using same
  have bounded {n : Nat} (h : F.valid n) (j : Nat) : F.digit n j<4*F.q j := by
    have := (occupancy h.1 h.1 (pos j)).2.2
    omega
  have digits := digits_unique _ _ _ _ (fun j _ => bounded pp j) (fun j _ => bounded rr j) eq
  let qs := moduli F.q 0 (F.height p)
  have mods : ∀ q, q∈qs → p%q=r%q := by
    intro q member
    obtain ⟨j,_,hi,rfl⟩ := index_of_member _ _ _ member
    have small : j<F.height p := by omega
    rw [pp.2 j small,rr.2 j (by omega),digits j small]
  by_cases e : p=r
  · exact e
  have lo := residue_product_bound qs (coprime_moduli _ cop _ _) mods e
  rw [←ht] at rs
  exact False.elim ((Nat.not_lt_of_ge lo) (Nat.max_lt.mpr ⟨ps,rs⟩))

/-- Word equality recovers the label even before the collision deletion. -/
theorem Coordinates.word_injective (F : Coordinates) (grow : ∀ j,2^(2*j+1)<F.q j)
    (cop : ∀ i j,j<i → Nat.Coprime (F.q i) (F.q j)) {p r : Nat}
    (pp : F.valid p) (rr : F.valid r) (hp : 0<F.height p)
    (ps : p≤2^(F.height p*F.height p)) (rs : r≤2^(F.height r*F.height r))
    (same : F.word p=F.word r) : p=r := by
  have pos (j : Nat) := Nat.lt_trans (Nat.pow_pos (by decide : 0<2)) (grow j)
  have ht := (F.collision_coordinates pos pp pp rr rr (Nat.le_refl _) (Nat.le_refl _) (by rw [same])).1
  have hr : 0<F.height r := ht ▸ hp
  have enough (h : Nat) (positive : 0<h) : 2^(h*h) < (moduli F.q 0 h).prod := by
    simpa using (modulus_growth F.q grow 0 h).2 positive
  exact F.word_injective_of_mass pos cop pp rr (Nat.lt_of_le_of_lt ps (enough _ hp))
    (Nat.lt_of_le_of_lt rs (enough _ hr)) same

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.Coordinates.word_positive
#print axioms DenseSidon.MixedRadix.Coordinates.word_below
#print axioms DenseSidon.MixedRadix.Coordinates.word_injective

#print axioms DenseSidon.MixedRadix.Coordinates.word_injective_of_mass
