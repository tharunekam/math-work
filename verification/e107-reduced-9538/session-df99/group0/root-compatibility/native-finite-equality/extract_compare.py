#!/usr/bin/env python3
"""Extract exact finite tables from two Root sources for a scoped Lean check.

This is not the canonical-import Root check. No source declarations are
rewritten: the shared type/index/Segment declarations must be byte-identical,
and the exact table declarations are placed in separate namespaces.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path


ORIGINAL_SHA256 = "e75848b7f627a9191da6bddb32df06ed577527ff3f27bee609d4b94183befb08"


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def slice_between(source: str, start: str, stop: str) -> str:
    assert source.count(start) == 1, ("nonunique start", start)
    begin = source.index(start)
    end = source.index(stop, begin + len(start))
    return source[begin:end]


def extract(source: str) -> dict[str, str]:
    point_start = "namespace OMA.E107ReachBridge\nprivate abbrev Point := Fin 16"
    point = slice_between(source, point_start, "end OMA.E107ReachBridge")
    point += "end OMA.E107ReachBridge\n"
    atom = slice_between(source, "private inductive Atom where", "private inductive Row where")
    array_start = ("set_option maxRecDepth 65536 in\n"
                   "set_option maxHeartbeats 0 in\n"
                   "theorem arrayReadOfListEq")
    segment = slice_between(source, "private structure Segment (α : Type) where", array_start)
    first_atom = re.search(r"^private def atomBlock\d+to\d+\b", source, flags=re.MULTILINE)
    assert first_atom, "no atomBlock declaration"
    first_atom_text = first_atom.group()
    array_read = slice_between(source, array_start, first_atom_text)
    entries = slice_between(source, "private def entries : Array Atom := #[", "private def Atom.OK")
    tab_read = slice_between(source, "private abbrev tabRead (x : Atom)", "private structure Segment")
    fast_tab = "private def fastTab (x : Atom) : Option Atom := atomBlock0to1926.lookup x.index\n"
    table = slice_between(source, first_atom_text, fast_tab) + fast_tab
    tab_eq_start = ("set_option maxRecDepth 65536 in\n"
                    "set_option maxHeartbeats 0 in\n"
                    "theorem tabRead_eq_fastTab")
    scan_start = ("set_option maxRecDepth 65536 in\n"
                  "set_option maxHeartbeats 0 in\n"
                  "theorem scanPoint")
    tab_eq = slice_between(source, tab_eq_start, scan_start)
    return dict(point=point, atom=atom, segment=segment, array_read=array_read,
                entries=entries, tab_read=tab_read, table=table, tab_eq=tab_eq)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("original", type=Path)
    parser.add_argument("compacted", type=Path)
    parser.add_argument("--out", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    old_bytes = args.original.read_bytes()
    new_bytes = args.compacted.read_bytes()
    assert sha(old_bytes) == ORIGINAL_SHA256, "unexpected original Root source"
    old, new = extract(old_bytes.decode()), extract(new_bytes.decode())
    for field in ("point", "atom", "segment", "array_read", "entries", "tab_read", "tab_eq"):
        assert old[field] == new[field], f"changed shared declaration block: {field}"
    count_atoms = lambda source: len(re.findall(r"\.(?:unused|orient|upper|lower|endpoint|five)\b", source))
    for side in (old, new):
        assert count_atoms(side["entries"]) == 1926
        assert count_atoms(side["table"]) == 1926
        assert not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", "\n".join(side.values()))
    header = (
        "import Lean\n\n"
        "/- Finite table extraction only. No canonical Root import or geometric theorem.\n"
        "   Shared definitions and both table bodies are copied verbatim from the\n"
        "   source hashes recorded in extraction-manifest.json. -/\n\n"
        "set_option autoImplicit false\n"
        "set_option relaxedAutoImplicit false\n"
        "set_option maxRecDepth 65536\n"
        "set_option maxHeartbeats 0\n\n"
    )
    body = header + old["point"] + "\nnamespace OMA.E107ReachCNF\nopen OMA.E107ReachBridge\n\n"
    body += old["atom"] + old["segment"] + old["array_read"]
    for label, source in (("Original", old), ("Compacted", new)):
        body += f"\nnamespace {label}\n\n"
        body += source["entries"] + source["tab_read"] + source["table"] + source["tab_eq"]
        body += f"end {label}\n"
    body += """
theorem complete_atom_table_eq :
    Original.atomBlock0to1926 = Compacted.atomBlock0to1926 := by rfl

theorem complete_lookup_eq :
    Original.atomBlock0to1926.lookup = Compacted.atomBlock0to1926.lookup := by rfl

theorem complete_fastTab_eq : Original.fastTab = Compacted.fastTab := by rfl

theorem complete_entries_eq : Original.entries = Compacted.entries := by rfl

theorem complete_table_count_eq : Compacted.atomBlock0to1926.count = 1926 := by rfl

theorem complete_array_to_compacted_table_eq :
    Original.entries.toList = Compacted.atomBlock0to1926.values := by rfl

#print axioms complete_atom_table_eq
#print axioms complete_lookup_eq
#print axioms complete_fastTab_eq
#print axioms complete_entries_eq
#print axioms complete_table_count_eq
#print axioms complete_array_to_compacted_table_eq
#print axioms Original.tabRead_eq_fastTab
#print axioms Compacted.tabRead_eq_fastTab

end OMA.E107ReachCNF
"""
    args.out.mkdir(parents=True, exist_ok=True)
    lean_path = args.out / "TableEquality.lean"
    lean_path.write_text(body)
    manifest = {
        "session_id": "sess-20261214-0410-df99",
        "scope": "finite atom-table extraction, equality, compilation and kernel replay only",
        "canonical_root_import_closure_checked": False,
        "official_stock_checker_accepted": False,
        "geometric_problem_proved": False,
        "original": {"path": str(args.original.resolve()), "sha256": sha(old_bytes), "bytes": len(old_bytes)},
        "compacted": {"path": str(args.compacted.resolve()), "sha256": sha(new_bytes), "bytes": len(new_bytes)},
        "generated_lean": {"path": str(lean_path.resolve()), "sha256": sha(body.encode()), "bytes": len(body.encode())},
        "shared_verbatim_blocks": {key: sha(value.encode()) for key, value in old.items() if key != "table"},
        "table_blocks": {
            label: {"sha256": sha(source["table"].encode()),
                    "atom_literal_count": count_atoms(source["table"]),
                    "atom_block_definition_count": len(re.findall(r"^private def atomBlock", source["table"], re.MULTILINE)),
                    "leaf_definition_count": len(re.findall(r"^private def atomBlock[^\n]+:= Segment.leaf", source["table"], re.MULTILINE))}
            for label, source in (("original", old), ("compacted", new))
        },
    }
    (args.out / "extraction-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
