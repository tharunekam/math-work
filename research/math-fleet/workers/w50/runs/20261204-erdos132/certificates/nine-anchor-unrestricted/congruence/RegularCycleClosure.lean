import RegularPathRigidity

namespace Erdos132.RegularPathRigidity

private theorem initial_chord {p : ℕ → ℂ} {z : ℂ} {n i : ℕ}
    (P : ∀ j<n,p j=p 0*z^j) (iN : i<n) :
    ‖p i-p 0‖=‖p 0‖*‖z^i-1‖ := by
  conv_lhs => rw [P i iN]
  rw [←norm_mul]
  congr 1
  ring

/-- The twelve successive rim points, with equal six- and seven-step chords
at the first site, form a thirteen-gon with one vertex deleted. -/
theorem punctured_thirteen (p : ℕ → ℂ) (base : p 0≠0)
    (radius : ∀ j<12,‖p j‖=‖p 0‖)
    (chord : ∀ j,j+1<12 → ‖p (j+1)-p j‖=‖p 1-p 0‖)
    (separate : ∀ i j,i<12 → j<12 → i≠j → p i≠p j)
    (equal : ‖p 6-p 0‖=‖p 7-p 0‖) :
    ∃ z : ℂ,z^13=1 ∧ z≠1 ∧ ∀ j<12,p j=p 0*z^j := by
  obtain ⟨z,unit,P⟩ := progression p (n:=12) (by decide) base radius chord
    (fun j h => separate j (j+2) (by omega) h (by omega))
  have nontrivial : z≠1 := by
    intro h
    apply separate 1 0 (by decide) (by decide) (by decide)
    simpa [h] using P 1 (by decide)
  have same : ‖z^6-1‖=‖z^7-1‖ := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr base)
    exact (initial_chord P (by decide : 6<12)).symm.trans
      (equal.trans (initial_chord P (by decide : 7<12)))
  exact ⟨z,order_of_six_seven unit nontrivial same,nontrivial,P⟩

/-- Closing any sufficiently long injective equichordal rim on the circle
forces the step to be a root of unity of the corresponding order. -/
theorem complete_cycle (p : ℕ → ℂ) {k : ℕ} (long : 1<k) (base : p 0≠0)
    (radius : ∀ j<k+1,‖p j‖=‖p 0‖)
    (chord : ∀ j,j+1<k+1 → ‖p (j+1)-p j‖=‖p 1-p 0‖)
    (separate : ∀ i j,i<k+1 → j<k+1 → i≠j → p i≠p j)
    (close : ‖p k-p 0‖=‖p 1-p 0‖) :
    ∃ z : ℂ,z^(k+1)=1 ∧ ∀ j<k+1,p j=p 0*z^j := by
  obtain ⟨z,unit,P⟩ := progression p (n:=k+1) (by omega) base radius chord
    (fun j h => separate j (j+2) (by omega) h (by omega))
  have distinct : z^k≠z := by
    intro h
    apply separate k 1 (by omega) (by omega) long.ne'
    exact (P k (by omega)).trans (by simpa [h] using (P 1 (by omega)).symm)
  have same : ‖z^k-1‖=‖z-1‖ := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr base)
    simpa only [pow_one] using (initial_chord P (by omega : k<k+1)).symm.trans
      (close.trans (initial_chord P (by omega : 1<k+1)))
  exact ⟨z,order_of_cycle unit distinct same,P⟩

end Erdos132.RegularPathRigidity
#print axioms Erdos132.RegularPathRigidity.punctured_thirteen
#print axioms Erdos132.RegularPathRigidity.complete_cycle
