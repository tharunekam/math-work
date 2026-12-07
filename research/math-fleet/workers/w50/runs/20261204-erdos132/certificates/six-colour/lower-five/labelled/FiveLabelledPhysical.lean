import FiveSixCatalogue
import FiveLabelledBank

namespace Erdos132.FiveLabelled
open Erdos132.PatternRestriction (Colouring Realizable label)
open Erdos132.SixHereditary (Padded)
open Erdos132.LabelledOrbit (key key_map)
open Erdos132.ReflectedPattern (digit)

private theorem all_orders : ∀ v : Fin 5 → Fin 5, Function.Injective v →
    ∃ o∈orders, ∀ i : Fin 5, site o i.val=(v i).val := by decide +kernel

private theorem well_formed : edges.all (fun e=>
    decide (e.1<5 ∧ e.2<5 ∧ e.1≠e.2))=true := by decide +kernel

def valueAt (d : Colouring 5 6) (e : ℕ × ℕ) : Fin 6 :=
  label d (Fin.ofNat 5 e.1) (Fin.ofNat 5 e.2)

def observed (d : Colouring 5 6) := key (edges.map (valueAt d))

private theorem numeric_edge (k : Erdos132.FiveSixSeed.Key) (b : 0<k.1∧k.1≤6)
    (i j : Fin 5) :
    (label (Padded 5 k b) i j).val =
      digit 5 k.2 (min i.val j.val) (max i.val j.val) % k.1 := by
  rcases le_total i j with h|h
  · have hv : i.val≤j.val := h
    simp only [label,min_eq_left h,max_eq_right h,min_eq_left hv,max_eq_right hv]
    rfl
  · have hv : j.val≤i.val := h
    simp only [label,min_eq_right h,max_eq_left h,min_eq_right hv,max_eq_left hv]
    rfl

/-- A rejected integer key rules out that *ordered* physical five-site face,
even when normalized hue names vary on different deletions. -/
theorem physical (d : Colouring 5 6) (live : Realizable d) : accepts (observed d)=true := by
  obtain ⟨k,member,b,⟨e⟩⟩ := Erdos132.FiveSixSeed.full d live
  let v := (Equiv.ofBijective e.site ⟨e.site.injective,Finite.surjective_of_injective e.site.injective⟩).symm
  obtain ⟨o,ho,decode⟩ := all_orders v v.injective
  let src (ij : ℕ × ℕ) := label (Padded 5 k b) (v (Fin.ofNat 5 ij.1)) (v (Fin.ofNat 5 ij.2))
  have lifts (i : Fin 5) : e.site (v i)=i :=
    (Equiv.ofBijective e.site ⟨e.site.injective,Finite.surjective_of_injective e.site.injective⟩).apply_symm_apply i
  have transfer : (edges.map src).map e.colour = edges.map (valueAt d) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro ij mem
    obtain ⟨il,jl,diff⟩ := of_decide_eq_true (List.all_eq_true.mp well_formed ij mem)
    have ne : (Fin.ofNat 5 ij.1) ≠ Fin.ofNat 5 ij.2 := by
      intro h
      exact diff (by simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt il,Nat.mod_eq_of_lt jl] using congrArg Fin.val h)
    have hh := e.edges _ _ (v.injective.ne ne)
    simpa only [Function.comp_apply,src,valueAt,lifts] using hh.symm
  have rekey : (edges.map src).map Fin.val = edges.map (fun ij=>
      digit 5 k.2 (min (site o ij.1) (site o ij.2)) (max (site o ij.1) (site o ij.2)) % k.1) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro ij mem
    obtain ⟨il,jl,_⟩ := of_decide_eq_true (List.all_eq_true.mp well_formed ij mem)
    have ci := decode (Fin.ofNat 5 ij.1)
    have cj := decode (Fin.ofNat 5 ij.2)
    simp only [Fin.val_ofNat,Nat.mod_eq_of_lt il,Nat.mod_eq_of_lt jl] at ci cj
    rw [ci,cj]
    exact numeric_edge k b _ _
  have equal : observed d=readWord k o := by
    unfold observed readWord
    rw [←transfer,key_map e.colour e.colour.injective,←rekey,key_map Fin.val (fun _ _ h=>Fin.ext h)]
  rw [equal]
  exact covered k member o ho
end Erdos132.FiveLabelled
#print axioms Erdos132.FiveLabelled.physical
