import TrueFreimanPhysicalSupportTypes
import PositiveLocalModelFromTrueRowAffinity

namespace E138Regularity.PhysicalProbeSampling
open Finset Classical MvPolynomial

/-- Affine vector charts for the occupied physical support types imply
all three-site interpolation tests, even if distinct genuine rows
have unrelated original supports. -/
theorem true_support_type_local_affinities {p n L : ℕ} [Fact p.Prime] {J : Type*}
    (S : Finset (Fin n→ZMod p)) (g : (Fin n→ZMod p)→ZMod p)
    (axis : J→Fin n) (A : J→Finset (ZMod p)) (cell : Fin n→Fin L→ZMod p)
    (V : Finset (Fin n→Fin L)) (c : Fin L→ZMod p)
    (original : ∀ w∈V, (fun i => cell i (w i))∈S)
    (catalogue : ∀ w∈V, ∀ i, ∃ t, axis t=i ∧ originalContextDomain S (fun j => cell j (w j)) i=A t)
    (offset slope : J→S→ZMod p)
    (charts : ∀ t (z : Fin L), cell (axis t) z∈A t →
      actualContextTypeVector S g (axis t) (A t) (cell (axis t) z)=
        (fun u => offset t u+c z*slope t u)) :
    ∀ i (w : Fin n→Fin L), w∈V → ∃ b a : ZMod p, ∀ z : Fin L, Function.update w i z∈V →
      g (fun j => cell j (Function.update w i z j))=b+c z*a := by
  intro i w hw
  obtain ⟨t,same,typeEq⟩ := catalogue w hw i
  subst i
  let context : S := ⟨fun j => cell j (w j),original w hw⟩
  refine ⟨offset t context,slope t context,?_⟩
  intro z hz
  have physical : (fun j => cell j (Function.update w (axis t) z j))=
      Function.update context.val (axis t) (cell (axis t) z) := by
    funext j
    by_cases eq : j=axis t
    · subst j
      simp
    · simp only [Function.update_of_ne eq,context]
  have belongs : cell (axis t) z∈A t := by
    rw [←typeEq]
    apply (mem_originalContextDomain _ _ _ _).mpr
    rw [←physical]
    exact original _ hz
  have eq := congrFun (charts t z belongs) context
  rw [physical]
  simpa only [actualContextTypeVector,context,if_pos typeEq] using eq

end E138Regularity.PhysicalProbeSampling
