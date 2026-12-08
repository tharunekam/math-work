import OriginalTranslateModelCertificate
import OriginalPrimeSharedAffineRows

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators

/-- The full original geometric certificate for a sparse one-dimensional
Freiman-six selector. The model has one alternative, the selected box
retains the entire input density, and its physical drift and polynomial
length are measured against the original prime. -/
theorem quantitative_sparse_one_axis_certificate {p : ℕ} [Fact p.Prime]
    (A : Finset (ZMod p)) (nonempty : A.Nonempty) (f : ZMod p → ZMod p)
    (law : IsAddFreimanHom 6 (A : Set (ZMod p)) Set.univ f)
    (r : ℕ) (rankPos : 1 ≤ r) (dense : 1 ≤ density A*(4:ℝ)^r)
    {d : ℝ} (mass : d*(p:ℝ) ≤ A.card) :
    ∃ T : Finset (AddChar (ZMod p) ℂ),
      T.card ≤ ⌈128*(Real.log 2+((4096*r^2*(r+2)^2 : ℕ) : ℝ)*Real.log (1/density A))⌉₊ ∧
      ∀ R ρ : ℝ, 16384 ≤ p → 1 ≤ R → (T.card : ℝ) ≤ R → 0 < ρ → ρ ≤ 1 →
        ρ ≤ density A/(8*max 1 (T.card : ℝ)) →
        64*R*Real.log (64/ρ) ≤ Real.log (p:ℝ) →
        ∃ L : ℕ, Real.exp (Real.log (p:ℝ)/(64*R)) ≤ (L:ℝ) ∧
          ∃ C : OriginalChartCertificate p 1 L
            (A.image (fun (x : ZMod p) (_i : Fin 1) => x)) (fun h => f (h 0)) d,
            C.cellCount = 1 ∧ C.alternatives = 1 := by
  classical
  obtain ⟨sets, ranks, atPrime⟩ := original_prime_shared_affine_rows
    (I := Unit) (V := fun _ => ZMod p) (fun _ => A) (fun _ => nonempty)
    (fun _ => f) (fun _ => law) (fun _ => r) (fun _ => rankPos) (fun _ => dense)
  refine ⟨sets (), ranks (), ?_⟩
  intro R ρ reserve rank cap pos one radius budget
  obtain ⟨q, L, slope, qp, lp, nz, budgetStep, width, rows⟩ :=
    atPrime 32 R ρ (by decide) (by simpa only [show (4*32)^2 = 16384 by decide] using reserve) rank (by simpa using cap)
      pos one (fun _ => radius) budget
  have qL : q ≤ q*L := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left q lp
  have Lq : L ≤ q*L := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right L qp
  have qsmall : q < p := by omega
  have fit : (1+1)*(2*L) ≤ p := by omega
  have drift : 8*((1+1)*(2*L))*(q : ZMod p).val ≤ p := by
    rw [ZMod.val_natCast_of_lt qsmall]
    calc
      _ = 32*(q*L) := by ring
      _ ≤ p := budgetStep
  let embed (x : ZMod p) : Fin 1 → ZMod p := fun _ => x
  have inj : Function.Injective embed := fun _ _ eq => congrFun eq 0
  have total : d*(Fintype.card (Fin 1 → ZMod p) : ℝ) ≤ (A.image embed).card := by
    rw [Finset.card_image_of_injective _ inj]
    simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_one] using mass
  refine ⟨L, width, certificate_from_all_translates (A.image embed) (fun h => f (h 0))
    total lp le_rfl (by decide : 0 < 1) (q : ZMod p) nz fit drift ?_⟩
  intro a
  obtain ⟨b, row⟩ := rows () (a 0)
  obtain ⟨c, poly⟩ := one_axis_physical_polynomial (q : ZMod p) (a 0) b (slope ()) nz
  refine ⟨fun _ => c, ?_⟩
  intro j hit
  let t := (j 0).val
  have ha : a 0+t • (q:ZMod p) ∈ A := by
    obtain ⟨x, hx, eq⟩ := mem_image.mp hit
    have atZero := congrFun eq 0
    change x = a 0 + (q : ZMod p)*(t : ZMod p) at atZero
    simpa only [atZero, nsmul_eq_mul, mul_comm (t : ZMod p)] using hx
  have uniform : (fun i => a i+(q : ZMod p)*((j i).val : ZMod p)) =
      (fun _ : Fin 1 => a 0+(q : ZMod p)*(t : ZMod p)) := by
    funext i
    rw [Subsingleton.elim i 0]
  refine ⟨0, ?_⟩
  rw [uniform, poly]
  simpa only [nsmul_eq_mul, mul_comm (t : ZMod p)] using (row t (j 0).isLt ha).symm

end E138Regularity.Higher
