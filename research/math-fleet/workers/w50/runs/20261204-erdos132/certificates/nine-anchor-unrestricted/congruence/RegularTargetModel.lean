import RegularPrimitivePalette

namespace Erdos132.RegularPathRigidity

noncomputable def rimLength (z : ℂ) (m c : ℕ) : ℝ :=
  if c<m/2 then ‖z^(c+1)-1‖ else 1

noncomputable def modelSite (z : ℂ) (center : Bool) (i : Fin 13) : ℂ :=
  if center && (i.val==12) then 0 else z^i.val

theorem model_injective {z : ℂ} {n : ℕ} (unit : ‖z‖=1)
    (power : ∀ a<n,∀ b<n,z^a=z^b → a=b)
    (center : Bool) (large : if center then 12≤n else 13≤n) :
    Function.Injective (modelSite z center) := by
  intro a b eq
  have nz : z≠0 := by intro h; simp [h] at unit
  have ha := a.isLt
  have hb := b.isLt
  cases center with
  | false =>
    have e : z^a.val=z^b.val := by simpa [modelSite] using eq
    change 13≤n at large
    exact Fin.ext (power _ (by omega) _ (by omega) e)
  | true =>
    change 12≤n at large
    by_cases ai : a.val=12
    · by_cases bi : b.val=12
      · exact Fin.ext (ai.trans bi.symm)
      · have e : (0:ℂ)=z^b.val := by simpa [modelSite,ai,bi] using eq
        exact False.elim ((pow_ne_zero _ nz) e.symm)
    · by_cases bi : b.val=12
      · have e : z^a.val=(0:ℂ) := by simpa [modelSite,ai,bi] using eq
        exact False.elim ((pow_ne_zero _ nz) e)
      · have e : z^a.val=z^b.val := by simpa [modelSite,ai,bi] using eq
        exact Fin.ext (power _ (by omega) _ (by omega) e)

theorem rim_pair {z : ℂ} {m : ℕ} (unit : ‖z‖=1) (period : z^m=1)
    {i j : ℕ} (ij : i<j) (bound : j<m) :
    ‖z^i-z^j‖=rimLength z m (min (j-i) (m-(j-i))-1) := by
  let k := min (j-i) (m-(j-i))
  have span : 0<k ∧ 2*k≤m := by
    dsimp [k]
    omega
  have eq : k-1+1=k := by omega
  have lt : k-1<m/2 := by omega
  rw [step_distance unit period ij.le bound.le]
  change ‖z^k-1‖=rimLength z m (k-1)
  rw [rimLength,if_pos lt,eq]

theorem rim_palette_injective {z : ℂ} {m : ℕ} (unit : ‖z‖=1)
    (power : ∀ a<m,∀ b<m,z^a=z^b → a=b) :
    Function.Injective (fun a : Fin (m/2) => rimLength z m a.val) := by
  intro a b e
  simp only [rimLength,if_pos a.isLt,if_pos b.isLt] at e
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  have equal := half_chords_distinct unit power
    (by omega : 0<a.val+1) (by omega : 0<b.val+1)
    (by omega : 2*(a.val+1)≤m) (by omega : 2*(b.val+1)≤m) e
  omega

end Erdos132.RegularPathRigidity
#print axioms Erdos132.RegularPathRigidity.model_injective
#print axioms Erdos132.RegularPathRigidity.rim_pair
#print axioms Erdos132.RegularPathRigidity.rim_palette_injective
