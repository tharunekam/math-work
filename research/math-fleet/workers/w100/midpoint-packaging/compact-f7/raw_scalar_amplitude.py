"""Rebuild the catalog scalar amplitude theorem from its native declaration graph."""
from pathlib import Path

import scalar_amplitude_jets
import stationary_density as density
import tensor_jet_interface as catalog

folder = Path(__file__).resolve().parent
work = folder.parent
roots = [
    *(density.PREFIX + name for name in (
        "Jet.value_scale", "Jet.value_literal", "Jet.affineSixth", "Jet.higherSixth",
        "Jet.Tree.realize", "Jet.fieldDerivatives", "symmetricPart_apply", "listForm",
    )),
    "MidpointCatalogBridge.smooth_lift",
    "MidpointCatalogBridge.symmetric_tensor",
]
density.TARGET += catalog.jet + catalog.bridge + (folder / "raw_scalar_converse.lean.inc").read_text()
result = density.run(
    folder / "F7.lean",
    work / "abstract-trajectory-graph/source-locations.json",
    work / "native-graph/native-exact-reachable.jsonl.gz",
    work / "packaging",
    folder / "RawScalarAmplitude.lean",
    additional_roots=roots,
)
assert result["utf8_bytes"] <= 512 * 1024
