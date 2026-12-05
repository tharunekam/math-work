"""Check the new catalog-to-native scalar law transfer separately from the sixth-table equality."""
from pathlib import Path
import stationary_density as extract
import tensor_jet_interface as interface
p=Path(__file__).resolve().parent
w=p.parent
registered=(p/"RegisteredFixedProduct.lean").read_text()
law=registered[registered.index("def JetScalarAmplitudeLaw :"):registered.index("theorem polynomial_coordinate_stationary (")]
read=registered[registered.index("private theorem linear_readout_calculus"):registered.index("/-- For a raw catalog tensor")]
raw=(p/"raw_scalar_jet_transfer.lean.inc").read_text()
raw=raw[:raw.index("/-- A scalar law on catalog tensors")].replace("private theorem native_scalar_law_of_readout","theorem native_scalar_law_of_readout")
raw+="\n#print axioms native_scalar_law_of_readout\nend MidpointCatalogJets\nend\n"
# The transfer treats the equality of the two sixth-order expressions as a hypothesis.
# Its proof needs only the definitions of the catalog symmetrization and the expression.
jet=interface.jet
start=jet.index("theorem symmetricJet_map")
end=jet.index("/--",start) if "/--" in jet[start:] else jet.index("def sixthValue",start)
assert jet.index("def sixthValue",start)>=end
jet=jet[:start]+jet[end:]
extract.ROOTS=["MidpointJetEquations.mono","K_symm","K_selfAdjoint","amplitude","directionProfile_apply"]
extract.TARGET="""
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
namespace EuclideanMidpointRigidity
"""+law+"""
end EuclideanMidpointRigidity
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor)
open EuclideanMidpointRigidity (Cubic)
namespace MidpointCatalogBridge.FixedProduct
"""+read.replace("private theorem cubic_readout","theorem cubic_readout")+"""
end MidpointCatalogBridge.FixedProduct
end
"""+jet+raw
extract.run(p/'F7.lean',w/'abstract-trajectory-graph/source-locations.json',w/'native-graph/native-exact-reachable.jsonl.gz',w/'packaging',p/'RawScalarTransfer.lean')
