"""Generate the sixth midpoint tensor expression and its equality proof with the native tree table."""
from pathlib import Path
import json
import stationary_density as extract
P=Path(__file__).resolve().parent
source=(P/'F7.lean').read_text()
def term_map(s):
    for a,b in [('Tree.direction','h'),('Tree.k','opK'),('Tree.j','opJ'),('Tree.hess','opH'),('Tree.third','opT'),('.k ','opK '),('.j ','opJ '),('.hess ','opH '),('.third ','opT ')]:s=s.replace(a,b)
    return s
start=source.index('def affineSixth : TimePolynomial :=')
middle=source.index('def higherSixth : TimePolynomial :=',start)
end=source.index('\nend EuclideanMidpointRigidity.Jet',middle)
def body(text, marker):
    lets,table=text.split(marker)
    lets=lets.split('let h := Tree.direction\n',1)[1]
    return term_map(lets),term_map(table.strip())
a,a_rows=body(source[start:middle],'scale (1/180) (literal ')
b,b_rows=body(source[middle:end],'literal ')
assert a_rows.endswith('])') and b_rows.endswith(']')
a_rows=a_rows[:-1]
start_text="""
noncomputable section
open Set
open scoped ContDiff
namespace MidpointCatalogJets

/-- Symmetrized spatial derivative at a list of directions. -/
def symmetricJet {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F : E → V) (p : E) (dirs : List E) : V :=
  (Fintype.card (Equiv.Perm (Fin dirs.length)) : ℝ)⁻¹ •
    ∑ π : Equiv.Perm (Fin dirs.length), iteratedFDeriv ℝ dirs.length F p (dirs.get ∘ π)

theorem symmetricJet_map {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) {F : E → V} {p : E} (hF : ContDiffAt ℝ ∞ F p) (dirs : List E) :
    symmetricJet (L ∘ F) p dirs = L (symmetricJet F p dirs) := by
  classical
  unfold symmetricJet
  rw [map_smul, map_sum, L.iteratedFDeriv_comp_left hF (by
    first | exact ENat.natCast_le_of_coe_top_le_withTop (N := ∞) le_rfl _ | simp)] <;> rfl

/-- Sixth-order vector for the four operation arities in the midpoint expansion. -/
def sixthValue {E : Type*} [AddCommGroup E] [Module ℝ E]
    (node : List E → E → E → E) (h : E) : E :=
  let opK := node []
  let opJ := fun p ↦ node [p]
  let opH := fun p q ↦ node [p,q]
  let opT := fun p q r ↦ node [p,q,r]
  let affineRows : List (ℚ × E) :=
"""
def indented(let_block,table):
    return '\n'.join('  '+s for s in let_block.rstrip().splitlines())+'\n    '+table.replace('\n','\n  ')+'\n'
jet=start_text+indented(a,a_rows)+'  let higherRows : List (ℚ × E) :=\n'+indented(b,b_rows)+'''
  ((1 / 180 : ℚ) : ℝ) • (affineRows.map (fun q ↦ (q.1 : ℝ) • q.2)).sum +
    (higherRows.map (fun q ↦ (q.1 : ℝ) • q.2)).sum

def sixthTensor {d : ℕ}
    (B : OMA.S_arxiv_2609_07551.Space d → OMA.S_arxiv_2609_07551.ConnectionTensor d)
    (p h : OMA.S_arxiv_2609_07551.Space d) : OMA.S_arxiv_2609_07551.Space d :=
  sixthValue (fun dirs u v ↦ symmetricJet B p dirs u v) h

end MidpointCatalogJets
end
'''
bridge='''
noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity.Jet
variable {d : ℕ}

theorem sixth_value_as_tensor_table (D : Derivatives d) (h : Space d) :
    value affineSixth (Tree.realize D h) 0 + value higherSixth (Tree.realize D h) 0 =
      MidpointCatalogJets.sixthValue (fun ps u v ↦ K (listForm D ps) u v) h := by
  rw [affineSixth, value_scale, value_literal, higherSixth, value_literal] <;> rfl

theorem listForm_eq_symmetricJet (F : Space d → Cubic d) (p : Space d) (dirs : List (Space d)) :
    listForm (fieldDerivatives F p) dirs = MidpointCatalogJets.symmetricJet F p dirs :=
  symmetricPart_apply (iteratedFDeriv ℝ dirs.length F p) dirs.get

set_option maxHeartbeats 1600000 in
theorem native_catalog_node_eq
    (L : Cubic d →L[ℝ] OMA.S_arxiv_2609_07551.ConnectionTensor d)
    (evaluate : ∀ c u v, L c u v = K c u v)
    (F : Space d → Cubic d) (p : Space d) (smooth : ContDiffAt ℝ ∞ F p) :
    (fun (ds : List (Space d)) (u v : Space d) ↦ K (listForm (fieldDerivatives F p) ds) u v) =
      (fun ds u v ↦ MidpointCatalogJets.symmetricJet (L ∘ F) p ds u v) := by
  funext ds u v
  let J := MidpointCatalogJets.symmetricJet F p ds
  have hm :
      MidpointCatalogJets.symmetricJet (L ∘ F) p ds = L J :=
    @MidpointCatalogJets.symmetricJet_map (Space d) (Cubic d)
      (OMA.S_arxiv_2609_07551.ConnectionTensor d) _ _
      (cubicNormedAddCommGroup d) (cubicNormedSpace d) _ _ L F p smooth ds
  calc
    K (listForm (fieldDerivatives F p) ds) u v = K J u v :=
      congrArg (fun c : Cubic d ↦ K c u v) (listForm_eq_symmetricJet F p ds)
    _ = L J u v := (evaluate J u v).symm
    _ = MidpointCatalogJets.symmetricJet (L ∘ F) p ds u v :=
      congrArg (fun c : OMA.S_arxiv_2609_07551.ConnectionTensor d ↦ c u v) hm.symm

set_option maxHeartbeats 1600000 in
theorem sixth_value_as_catalog_tensor
    (L : Cubic d →L[ℝ] OMA.S_arxiv_2609_07551.ConnectionTensor d)
    (evaluate : ∀ c u v, L c u v = K c u v)
    (F : Space d → Cubic d) (p h : Space d) (smooth : ContDiffAt ℝ ∞ F p) :
    value affineSixth (Tree.realize (fieldDerivatives F p) h) 0 +
      value higherSixth (Tree.realize (fieldDerivatives F p) h) 0 =
        MidpointCatalogJets.sixthTensor (L ∘ F) p h :=
  (sixth_value_as_tensor_table (fieldDerivatives F p) h).trans
    (congrArg (fun node : List (Space d) → Space d → Space d → Space d ↦
      MidpointCatalogJets.sixthValue node h) (native_catalog_node_eq L evaluate F p smooth))

#print axioms sixth_value_as_catalog_tensor
end EuclideanMidpointRigidity.Jet
end
'''
if __name__=='__main__':
    # Store the catalog-side expression on its own for use in registered statements.
    (P/'CatalogSixthExpression.lean').write_text(source[:source.index('\nsection\n')]+jet)
    extract.ROOTS=['Jet.value_scale','Jet.value_literal','Jet.affineSixth','Jet.higherSixth','Jet.Tree.realize','Jet.fieldDerivatives','symmetricPart_apply','listForm']
    extract.TARGET=jet+bridge
    extract.run(P/'F7.lean',P.parent/'abstract-trajectory-graph/source-locations.json',P.parent/'native-graph/native-exact-reachable.jsonl.gz',P.parent/'packaging',P/'TensorJetBridge.lean')
