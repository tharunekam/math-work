import PermutationInverse
import Statement

namespace OeisA271648.Coding

open Scanner

private def getWord {N : ℕ} (w : List Letter) (h : w.length=N) : Fin N → Letter :=
  fun i => w.get (Fin.cast h.symm i)

private theorem ofFn_getWord {N : ℕ} (w : List Letter) (h : w.length=N) :
    List.ofFn (getWord w h) = w := by
  subst N
  change List.ofFn w.get = w
  exact List.ofFn_get w

private theorem function_eq_of_word_eq {N : ℕ} {f g : Fin N → Letter}
    (h : List.ofFn f = List.ofFn g) : f=g :=
  List.ofFn_injective h

private noncomputable def uniqueEquiv {α β : Type*} (R : α → β → Prop)
    (hforward : ∀ a, ∃! b, R a b) (hbackward : ∀ b, ∃! a, R a b) : α ≃ β := by
  classical
  let f a := Classical.choose (hforward a).exists
  let g b := Classical.choose (hbackward b).exists
  have hf a : R a (f a) := Classical.choose_spec (hforward a).exists
  have hg b : R (g b) b := Classical.choose_spec (hbackward b).exists
  exact ⟨f,g,fun a => (hbackward (f a)).unique (hg _) (hf _),
    fun b => (hforward (g b)).unique (hf _) (hg _)⟩

set_option maxHeartbeats 0 in
/-- Transport the existential recognition test to cardinalities without
counting either markings or embeddings. -/
theorem count_by_recognition {N : ℕ} (good : Equiv.Perm (Fin N) → Prop)
    {hosts : Finset (Equiv.Perm (Fin N))} {words : Finset (Fin N → Letter)}
    (host_spec : ∀ π, π ∈ hosts ↔ good π)
    (word_spec : ∀ f, f ∈ words ↔ Recognized (List.ofFn f))
    (hwidth : ∀ π, good π → WidthFour π)
    (hclosed : ∀ w : List Letter, Recognized w → ∃ edges, Complete w edges)
    (hagrees : ∀ (π : Equiv.Perm (Fin N)) (w : List Letter),
      Encodes π w → (good π ↔ Recognized w)) :
    hosts.card = words.card := by
  classical
  let R (a : ↥hosts) (b : ↥words) := Encodes a.val (List.ofFn b.val)
  have forward (a : ↥hosts) : ∃! b : ↥words, R a b := by
    have ha : good a.val := (host_spec a.val).mp a.property
    obtain ⟨w,hw⟩ := exists_encoding (hwidth a.val ha)
    let f := getWord w hw.1
    have hf : List.ofFn f=w := ofFn_getWord w hw.1
    have hrec := (hagrees a.val w hw).mp ha
    have hfm : f ∈ words := (word_spec f).mpr (by rwa [hf])
    let b : ↥words := ⟨f,hfm⟩
    have hb : R a b := by change Encodes a.val (List.ofFn f); rw [hf]; exact hw
    refine ⟨b,hb,?_⟩
    intro b' hb'
    exact Subtype.ext (function_eq_of_word_eq (encoding_word_unique hb' hb))
  have backward (b : ↥words) : ∃! a : ↥hosts, R a b := by
    have hb : Recognized (List.ofFn b.val) := (word_spec b.val).mp b.property
    obtain ⟨edges,he⟩ := hclosed _ hb
    obtain ⟨π,hπ,hu⟩ := complete_unique_permutation (show (List.ofFn b.val).length = N by simp) he
    have hm : π∈hosts := (host_spec π).mpr ((hagrees π _ hπ).mpr hb)
    exact ⟨⟨π,hm⟩,hπ,fun a ha => Subtype.ext (hu a.val ha)⟩
  have result := Fintype.card_congr (uniqueEquiv R forward backward)
  exact (Fintype.card_coe hosts).symm.trans (result.trans (Fintype.card_coe words))

set_option maxHeartbeats 0 in
theorem countHosts_eq_countWords (n : ℕ)
    (hwidth : ∀ π, ContainsPairs n π → WidthFour π)
    (hclosed : ∀ w : List Letter, Recognized w → ∃ edges, Complete w edges)
    (hagrees : ∀ (π : Equiv.Perm (Fin (2*n+3))) (w : List Letter),
      Encodes π w → (ContainsPairs n π ↔ Recognized w)) :
    countHosts n = countWords (2*n+3) := by
  unfold countHosts countWords
  apply count_by_recognition (ContainsPairs n) (hwidth := hwidth) (hclosed := hclosed) (hagrees := hagrees)
  · intro π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · intro f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end OeisA271648.Coding
