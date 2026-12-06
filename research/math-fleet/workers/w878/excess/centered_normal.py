"""Extend the existing order-35 tree normalization with both prescribed centers.

Usage: python centered_normal.py existing-Normal35.lean output-Normal35.lean
The previous general normalization and all existing clients retain their types.
"""
from pathlib import Path
import argparse

cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument("source",type=Path)
cli.add_argument("output",type=Path)
args=cli.parse_args()
src=args.source.read_text()
start=src.index("lemma normalize_edge_tree {")
end=src.index("/- ### Section 4:",start)
lemma=src[start:end]
signature=lemma[:lemma.index(" := by")]
new=lemma.replace("lemma normalize_edge_tree {","lemma normalize_edge_tree_with_center {",1)
new=new.replace("(∀ p, pstar = some p → ∀ l", "σ ⟨20, by omega⟩ = x₀ ∧ τ ⟨26, by omega⟩ = z₀ ∧\n      (∀ p, pstar = some p → ∀ l",1)
line="  refine ⟨σ, τ, h.perm σ τ, ?_, ?_⟩"
assert new.count(line)==1
new=new.replace(line, """  have hcenterP : σ ⟨20, by omega⟩ = x₀ := hσ (20 : Fin 31)
  have hcenterL : τ ⟨26, by omega⟩ = z₀ := hτ (26 : Fin 31)
  refine ⟨σ, τ, h.perm σ τ, ?_, hcenterP, hcenterL, ?_⟩""")
wrapper=signature+''' := by
  obtain ⟨p,q,hv,ht,_,_,hstar⟩ :=
    normalize_edge_tree_with_center hn h x₀ x₁ z₀ hx01 hx0z hx1z pstar hpstar
  exact ⟨p,q,hv,ht,hstar⟩

theorem normalized_at {R : Fin 35 → Fin 35 → Bool} (h : ValidInc 35 R) (x z : Fin 35)
    (hx : R x z = true) :
    ∃ p q : Equiv.Perm (Fin 35), p 20 = x ∧ q 26 = z ∧ HasTree 35 (fun i j => R (p i) (q j)) := by
  obtain ⟨y, _, _, hy, _, hyz, _⟩ := two_others (h.cols z) hx
  obtain ⟨p,q,_,ht,hp,hq,_⟩ := normalize_edge_tree_with_center (by decide) h x y z hy.symm hx hyz none
    (fun _ he => by cases he)
  exact ⟨p,q,hp,hq,ht⟩

'''
args.output.write_text(src[:start]+new+wrapper+src[end:])
