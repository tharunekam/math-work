import CyclotomicPhysicalSpokes

namespace Erdos132.CyclotomicSpokeBudget

open Erdos132.SplitCircle
open scoped Classical

/-- Equal characteristic-zero labels remain equal and old ones remain old.
Every distinct unlisted residue therefore consumes a distinct original label. -/
theorem new_labels_le {X α β : Type*} (A : Finset X) (f : X → α) (g : X → β)
    (oldA : Finset α) (oldB : Finset β)
    (old : ∀ x ∈ A, f x ∈ oldA → g x ∈ oldB)
    (same : ∀ x ∈ A, ∀ y ∈ A, f x=f y → g x=g y) :
    (A.image g \ oldB).card ≤ (A.image f \ oldA).card := by
  classical
  let V := A.image g \ oldB
  let W := A.image f \ oldA
  have source (v : V) : ∃ x ∈ A, g x=v.val :=
    Finset.mem_image.mp (Finset.mem_sdiff.mp v.property).1
  let x (v : V) := Classical.choose (source v)
  have selected (v : V) : x v ∈ A ∧ g (x v)=v.val := Classical.choose_spec (source v)
  let label (v : V) := f (x v)
  have lands (v : V) : label v∈W := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨x v,(selected v).1,rfl⟩,?_⟩
    intro h
    have mem := old (x v) (selected v).1 h
    rw [(selected v).2] at mem
    exact (Finset.mem_sdiff.mp v.property).2 mem
  have inj : Function.Injective label := by
    intro a b h
    apply Subtype.ext
    exact (selected a).2.symm.trans ((same _ (selected a).1 _ (selected b).1 h).trans (selected b).2)
  calc
    V.card = V.attach.card := Finset.card_attach.symm
    _ ≤ W.card := Finset.card_le_card_of_injOn label (fun v _ => lands v)
      (fun _ _ _ _ h => inj h)

/-- Certificate form: the same Q is an eligible outsider and its complete
unlisted residue count satisfies the original cardinal budget. The selected
set of old labels may consist of the positive polygon chords alone. -/
theorem physical_budget {p t : ℕ} [Fact p.Prime] (large : 3<p) (ht : 0<t)
    {z : ℂ} {g : ZMod p} (hz : IsPrimitiveRoot z t) (order : orderOf g=t)
    (x : ℂ) (nc : x≠0) (oc : ‖x‖≠1)
    (I E : Fin 3 → Fin t) (inj : Function.Injective I)
    (three : ∀ a, dist x (z^(I a).val)=dist 1 (z^(E a).val))
    (H B : Finset (Fin t)) {s : ℕ}
    (budget : ((H.image (fun a => dist x (z^a.val))) \
        (B.image (fun a => dist 1 (z^a.val)))).card ≤ s) :
    ∃ Q : ZMod p × ZMod p, Q≠(0,0) ∧ Q.1*Q.2≠1 ∧
      (∀ i, square Q (g^(I i).val)=chord (g^(E i).val)) ∧
      ((H.image (fun a => square Q (g^a.val))) \
        B.image (fun a => chord (g^a.val))).card ≤ s := by
  classical
  obtain ⟨Q,noncentral,off,old,same⟩ :=
    Erdos132.CyclotomicPhysicalSpokes.physical_outsider large ht hz order x nc oc I E inj three
  refine ⟨Q,noncentral,off,fun i => old _ _ (three i),?_⟩
  refine le_trans ?_ budget
  apply new_labels_le
  · intro a _ h
    obtain ⟨e,mem,eq⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨e,mem,(old a e eq.symm).symm⟩
  · exact fun a _ b _ => same a b

#print axioms Erdos132.CyclotomicSpokeBudget.new_labels_le
#print axioms Erdos132.CyclotomicSpokeBudget.physical_budget

end Erdos132.CyclotomicSpokeBudget
