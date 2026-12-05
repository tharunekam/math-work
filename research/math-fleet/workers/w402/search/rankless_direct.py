"""Reproduce a direct-distance Lean proof using only independently checked positive graph data."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import re

from audit_geodesic import inspect_certificate
from compact_local import compress, render_compact
from numerical_core import declarations
from paged_local import pack_page_sources
from rankless_model import replace_references
from saturated_local import encode_saturated

SUPPORT = [
    ("DegreeGrowth", "missing_neighbor grow_one".split()),
    ("NamedSearch", None),
    ("MarkedCopy", None),
    ("CycleWitness", "cycle_of_ring".split()),
    ("RowCertificate", "edgeBit edgeBit_sound closed Dyadic closed_sound Outcome SearchRow checkedCopy checkedCopy_sound actionValid SearchRow.action".split()),
    ("Geodesic", "geodesic_position".split()),
    ("GeodesicSeed", "pathLabel pathPosition position_label label_position position_le namedPathEdges named_path_embedding".split()),
    ("Shortcuts", None),
    ("GuardedRows", None),
    ("GeodesicPlacement", "pathLabel_le walk_end_positions geodesic_placement".split()),
    ("ExactGuards", "MetricWitness crowdOK metricOK placement_name_injective crowded_mark_impossible".split()),
    ("LocalDegree", None),
    ("PackedRows", "belowMask triangularIndex unpackEdges unpackImages".split()),
    ("PackedRing", "base64Digit readWord leadingZeroBits variableField".split()),
    ("CompactLocal", "graphChanges compactGraphField".split()),
    ("SaturatedLocal", "insertNeighbor saturatedMark saturatedNeighbor squareAcross forcedLocal".split()),
    ("NeighborLocal", "maskAdj maskNeighborhoods rankedNeighborPath extendedNeighbors neighborResidual".split()),
    ("RanklessLocal", None),
]


def numerical_banks(source):
    bank = re.compile(r"private def bank\d+ : Array String := #\[([^\]]*)\]\n\n")
    groups = [re.findall(r'"([A-Za-z0-9+/]+)"', match[1]) for match in bank.finditer(source)]
    if not groups or any(not 1 <= len(group) <= 32 for group in groups):
        raise ValueError("invalid stored row banks")
    first = source.index("private def bank0")
    end = source.index("private def bases")
    chunks = ',\n  '.join('"' + '.'.join(group) + '"' for group in groups)
    source = source[:first] + "private def cells : Array String := #[\n  " + chunks + "]\n\n" + source[end:]
    source, changed = re.subn(r'  let text := .*?\[i%32\]\?\.getD ""',
                              '  let text := (((cells[k]?.getD "").splitOn ".")[i%32]?).getD ""', source)
    if changed != 1:
        raise ValueError("unexpected bank lookup")
    return re.sub(r"  eightBlocks\n(?:    \(by decide \+kernel\)\n){8}",
                  "  by apply eightBlocks <;> decide +kernel\n", source)


def helper_source(lean):
    imports = set()
    blocks = []
    for module, names in SUPPORT:
        source = (lean / f"{module}.lean").read_text()
        imports.update(re.findall(r"^import (Mathlib\.\S+)$", source, re.M))
        present = set()
        for header, declaration in declarations(source):
            match = re.match(r"^(?:def|abbrev|theorem|structure|inductive)\s+([a-zA-Z_][\w.]*)", header)
            if not match:
                continue
            name = match[1]
            if names is None or name in names:
                blocks.append(declaration)
                present.add(name)
        if names is not None and set(names) != present:
            raise ValueError(f"{module} lacks one of {names}")
    return "\n".join([*["import " + module for module in sorted(imports)], "",
                      "namespace Erdos64BoundedCycles", "", "open SimpleGraph", "",
                      "\n\n".join(blocks), "", "end Erdos64BoundedCycles", ""])


def numerical_source(worker, distance):
    archive = worker / "search/certificates" / f"near-distance{distance}.json.gz"
    with gzip.open(archive, "rt") as stream:
        data = json.load(stream)
    original = inspect_certificate(data)
    data, transformation = replace_references(data)
    rewritten = inspect_certificate(data)
    if (original["distance"], original["bound"]) != (rewritten["distance"], rewritten["bound"]):
        raise ValueError("the positive-graph scope changed")
    counters = Counter()
    payload = [encode_saturated(i, row, counters, omit_cycle_ranks=True)
               for i, row in enumerate(data["rows"])]
    bases, cells = compress(payload)
    template = render_compact(data, bases, cells, "RanklessLocal", "decodeRanklessCell")
    rows, packed = pack_page_sources(template)
    if rows != rewritten["rows"]:
        raise ValueError("wrong finite proof extent")
    content = numerical_banks(packed)
    content = re.sub(r"^import \S+\n", "", content, flags=re.M).replace("W402", "Erdos64BoundedCycles").strip()
    return content, rows, transformation


def direct_packet(worker, distance, output):
    content, rows, transformation = numerical_source(worker, distance)
    manifest = json.loads((worker / "checker/direct-packet.json").read_bytes())
    item, = [entry for entry in manifest["cases"] if entry["role"] == f"direct distance {distance}"]
    proof_id = Path(item["path"]).stem
    parent, child = proof_id.rsplit(".H", 1)
    module = "R_" + parent.replace(".", "_")
    helper = helper_source(worker / "lean")
    full = "\n".join(["import OMAReductions." + module, helper.rstrip(), "", content, "",
                      f"theorem OMA.solution : OMA.{module}.H{child} := by",
                      "  intro V _ G _ a b conn distance cap floor ordinary atA atB near",
                      f"  exact Erdos64BoundedCycles.LocalDistance{distance}.complete G conn distance cap floor ordinary atA atB near", ""])
    raw = full.encode()
    if len(raw) != item["bytes"] or hashlib.sha256(raw).hexdigest() != item["sha256"]:
        raise ValueError("regenerated Lean source differs from the archived literal candidate")
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(raw)
    return {"sha256": item["sha256"], "bytes": len(raw), "rows": rows, "transform": transformation}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("distance", type=int, choices=(2, 3, 4, 5, 9))
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print(json.dumps(direct_packet(args.worker.resolve(), args.distance, args.output), sort_keys=True))
