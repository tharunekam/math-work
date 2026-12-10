import RootCounts

/-!
# Sound propagation of the point-line distance balance

For a point x and a line z, the number of distant points on z equals the
number of lines through x distant from z. Lower bounds on one side and
upper bounds on the other must therefore overlap. When they meet, both
sets of witnesses are determined exactly. No external search is trusted.

Session sess-20261210-0059-a615.
-/
namespace Cage70.Geometry.Balance
open Finset Erdos64Cage35

variable {n : ℕ} {R : Fin n → Fin n → Bool}

def P (R : Fin n → Fin n → Bool) (x z : Fin n) : Finset (Fin n) :=
  univ.filter fun u => distant R x u ∧ R u z = true

def L (R : Fin n → Fin n → Bool) (x z : Fin n) : Finset (Fin n) :=
  univ.filter fun w => R x w = true ∧ distant (fun l u => R u l) w z

theorem balance (h : ValidInc n R) (x z : Fin n) :
    (P R x z).card = (L R x z).card := counts_equal h x z

theorem interval (h : ValidInc n R) {x z : Fin n} {lo hi : Finset (Fin n)} {cap : ℕ}
    (pa : lo ⊆ P R x z) (lb : L R x z ⊆ hi) (hc : (P R x z).card ≤ cap) :
    lo.card ≤ min cap hi.card := by
  have eq := balance h x z
  exact (card_le_card pa).trans (le_min hc (eq.le.trans (card_le_card lb)))

theorem saturated (h : ValidInc n R) {x z : Fin n} {lo hi : Finset (Fin n)} {cap : ℕ}
    (pa : lo ⊆ P R x z) (lb : L R x z ⊆ hi) (hc : (P R x z).card ≤ cap)
    (touch : min cap hi.card ≤ lo.card) : P R x z = lo := by
  have eq := balance h x z
  exact (eq_of_subset_of_card_le pa
    ((le_min hc (eq.le.trans (card_le_card lb))).trans touch)).symm

theorem raw_saturated (h : ValidInc n R) {x z : Fin n} {lo hi : Finset (Fin n)}
    (pa : lo ⊆ P R x z) (lb : L R x z ⊆ hi) (touch : hi.card ≤ lo.card) :
    L R x z = hi := by
  exact eq_of_subset_of_card_le lb
    (touch.trans ((card_le_card pa).trans (balance h x z).le))

theorem lower_subset {x z : Fin n} {mandatory marked : Finset (Fin n)}
    (d : ∀ u ∈ mandatory, distant R x u)
    (e : ∀ u ∈ marked, R u z = true) :
    mandatory ∩ marked ⊆ P R x z := by
  intro u hu
  obtain ⟨hm, he⟩ := mem_inter.mp hu
  exact mem_filter.mpr ⟨mem_univ _, d u hm, e u he⟩

theorem upper_subset {x z : Fin n} {possible allowed : Finset (Fin n)}
    (d : ∀ l, distant (fun a b => R b a) l z → l ∈ possible)
    (e : ∀ l, R x l = true → l ∈ allowed) :
    L R x z ⊆ allowed ∩ possible := by
  intro l hl
  obtain ⟨he, hd⟩ := (mem_filter.mp hl).2
  exact mem_inter.mpr ⟨e l he, d l hd⟩

theorem exclude_extra {x z u : Fin n} {lo : Finset (Fin n)}
    (tight : P R x z = lo) (miss : u ∉ lo) :
    (R u z = true → ¬ distant R x u) ∧ (distant R x u → R u z = false) := by
  have bad (hd : distant R x u) (he : R u z = true) : False := by
    apply miss
    rw [← tight]
    exact mem_filter.mpr ⟨mem_univ _, hd, he⟩
  constructor
  · exact fun he hd => bad hd he
  · intro hd
    cases e : R u z with
    | false => rfl
    | true => exact (bad hd e).elim

theorem force_every {x z l : Fin n} {hi : Finset (Fin n)}
    (tight : L R x z = hi) (mem : l ∈ hi) :
    R x l = true ∧ distant (fun a b => R b a) l z := by
  rw [← tight] at mem
  exact (mem_filter.mp mem).2

/-- At a missing cross-side witness, a marked incidence excludes a distant
pair and a mandatory distant pair excludes an incidence. -/
theorem transport_prune (h : ValidInc n R) {x z u : Fin n} {hi : Finset (Fin n)}
    (lb : L R x z ⊆ hi) (empty : hi = ∅) :
    (R u z = true → ¬ distant R x u) ∧ (distant R x u → R u z = false) := by
  have tight : P R x z = ∅ := by
    exact saturated (cap := (P R x z).card) h (empty_subset _) lb le_rfl
      (by rw [empty]; simp)
  exact exclude_extra tight (notMem_empty _)

end Cage70.Geometry.Balance
#print axioms Cage70.Geometry.Balance.interval
#print axioms Cage70.Geometry.Balance.saturated
#print axioms Cage70.Geometry.Balance.raw_saturated
#print axioms Cage70.Geometry.Balance.lower_subset
#print axioms Cage70.Geometry.Balance.upper_subset
#print axioms Cage70.Geometry.Balance.exclude_extra
#print axioms Cage70.Geometry.Balance.force_every
#print axioms Cage70.Geometry.Balance.transport_prune
