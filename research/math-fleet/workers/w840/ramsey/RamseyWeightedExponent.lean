import RamseyWeightedFortyOne

namespace Erdos77WeightedCells

open Erdos77Rules Erdos77CellRules Finset

theorem weighted_exponential_certificate {k q : ℕ} (big : 2^40 ≤ k) (few : q ≤ 2^(k/191)) :
    let l := (k+40)/41
    let A := (k+39).choose 40
    (4*q)^41 * (A.choose 41) * (3258^l+40*(2*l)+A+82) ≤ 2^((k-6)/2) :=
  weighted_exponential_certificate_26 ((by decide : (2:ℕ)^26 ≤ 2^40).trans big) few

theorem single_atom_doubling {Label : Type*} [DecidableEq Label]
    {N k q : ℕ} (big : 2^40 ≤ k) (qp : 0<q) (few : q ≤ 2^(k/191))
    (size : 2^((k-6)/2) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N × Fin N → Label) (f : Label → Label → Bool → Bool → Bool) (a : Label)
    (density : N*N ≤ q*(∑ w : Fin N, (univ.filter (fun v : Fin N => lab (v,w)=a)).card)) :
    ∃ c, ∃ e : Fin (2*k) ↪ Fin N × Fin N, mono (cellRule (colorOf G) (colorOf H) lab f) c e := by
  let l := (k+40)/41
  have huge : 1099511627776 ≤ k := big
  exact doubling_of_one_heavy_label N k q l (by omega) qp (by dsimp [l]; omega)
    ((weighted_exponential_certificate big few).trans size) G H gr gb hr hb lab f a density

theorem every_successful_label_is_sparse {Label : Type*} [DecidableEq Label]
    {N k : ℕ} (big : 2^40 ≤ k) (size : 2^((k-6)/2) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N × Fin N → Label) (f : Label → Label → Bool → Bool → Bool)
    (avoid : ∀ c, ¬ ∃ e : Fin (2*k) ↪ Fin N × Fin N,
      mono (cellRule (colorOf G) (colorOf H) lab f) c e) (a : Label) :
    2^(k/191)*(∑ w : Fin N, (univ.filter (fun v : Fin N => lab (v,w)=a)).card) < N*N := by
  by_contra! dense
  obtain ⟨c, hit⟩ := single_atom_doubling big (Nat.pow_pos (by decide)) (le_refl _) size
    G H gr gb hr hb lab f a dense
  exact avoid c hit

end Erdos77WeightedCells

#print axioms Erdos77WeightedCells.weighted_exponential_certificate
#print axioms Erdos77WeightedCells.single_atom_doubling
#print axioms Erdos77WeightedCells.every_successful_label_is_sparse
