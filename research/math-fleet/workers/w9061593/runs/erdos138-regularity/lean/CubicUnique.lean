import CubicBlockOrbit
import CubicRuns

namespace E138Regularity.Straightening

def gridPosition (r W : ℕ) (z : ℕ × ℕ × ℕ) : ℕ :=
  z.2.1 + r*(z.2.2 + W*z.1)

def gridRange (L r W : ℕ) (z : ℕ × ℕ × ℕ) : Prop :=
  z.1 < (L-1)/(r*W)+1 ∧ z.2.1 < r ∧ z.2.2 < W

def blockStart (a c p : ℤ) (r W : ℕ) (z : ℕ × ℕ × ℕ) : ℤ :=
  (a+((z.2.1+r*(W*z.1) : ℕ):ℤ)*c)%p

def liftedValue (a c p d : ℤ) (r W : ℕ) (z : ℕ × ℕ × ℕ) (n : ℤ) : ℤ :=
  blockStart a c p r W z + (z.2.2:ℤ)*d - n*p

theorem index_residue (a c p t d : ℤ) (r W : ℕ) (z : ℕ × ℕ × ℕ)
    (eqn : (r:ℤ)*c=t*p+d) :
    (a+(gridPosition r W z:ℤ)*c)%p = (blockStart a c p r W z+(z.2.2:ℤ)*d)%p := by
  unfold gridPosition blockStart
  push_cast
  exact orbit_in_block a c p t r W z.1 z.2.1 z.2.2 d eqn

/-- Every supported original index has exactly one block, local position
and integer lift. This identity supplies a genuine disjoint decomposition
without losing residues that cross zero. -/
theorem unique_supported_code {a c p t d M : ℤ} {L r W j : ℕ}
    (hp : 0 < p) (hM : M < p) (hr : 0 < r) (hW : 0 < W) (hj : j < L)
    (eqn : (r:ℤ)*c=t*p+d) (short : |d| * ((W:ℤ)+1) ≤ p)
    (hit : 1 ≤ (a+(j:ℤ)*c)%p ∧ (a+(j:ℤ)*c)%p ≤ M) :
    ∃! z : (ℕ × ℕ × ℕ) × ℤ,
      (gridRange L r W z.1 ∧ j = gridPosition r W z.1) ∧
      -1 ≤ z.2 ∧ z.2 ≤ 1 ∧
        1 ≤ liftedValue a c p d r W z.1 z.2 ∧ liftedValue a c p d r W z.1 z.2 ≤ M := by
  obtain ⟨g,⟨hb,hv,hu,hjG⟩,uniqueG⟩ := block_coordinates hr hW hj
  have equal : j = gridPosition r W g := hjG
  let x := blockStart a c p r W g
  have hx : 0 ≤ x ∧ x < p := ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  have huZ : (0:ℤ) ≤ g.2.2 ∧ (g.2.2:ℤ) ≤ W := ⟨Int.natCast_nonneg _,by exact_mod_cast hu.le⟩
  have rect : (a+(j:ℤ)*c)%p = (x+(g.2.2:ℤ)*d)%p := by
    rw [equal]
    exact index_residue a c p t d r W g eqn
  rw [rect] at hit
  obtain ⟨n,hn,uniqueN⟩ := (supported_index_iff hp hM hx huZ short).mp hit
  refine ⟨(g,n),⟨⟨⟨hb,hv,hu⟩,equal⟩,hn⟩,?_⟩
  rintro ⟨g',n'⟩ ⟨⟨⟨hb',hv',hu'⟩,hg'⟩,hn'⟩
  have same : g' = g := uniqueG g' ⟨hb',hv',hu',hg'⟩
  subst g'
  exact Prod.ext rfl (uniqueN n' hn')

end E138Regularity.Straightening
