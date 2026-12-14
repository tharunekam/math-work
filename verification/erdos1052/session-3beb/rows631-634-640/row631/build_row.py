"""Render kernel-checkable row modules from untrusted literal cursor witnesses."""
import argparse
import hashlib
import json
from pathlib import Path
import re


def write_new(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        raise RuntimeError(f"refusing to overwrite {path}")
    path.write_text(text)
    return {"path": str(path), "bytes": len(text.encode()),
            "sha256": hashlib.sha256(text.encode()).hexdigest()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--selection", type=Path, required=True)
    parser.add_argument("--packet", type=int, required=True)
    parser.add_argument("--cursors", type=Path, required=True)
    parser.add_argument("--chunk", type=int, default=32)
    parser.add_argument("--source-dir", type=Path, required=True)
    parser.add_argument("--evidence-dir", type=Path, required=True)
    args = parser.parse_args()
    selection = json.loads(args.selection.read_text())
    selected = next(r for r in selection["rows"] if r["index"] == args.packet)
    row = selected["row"]
    base, cell, mode = row["base"], row["certificate"], row["mode"]
    if mode not in ("ordinary", "sixHoles") or args.chunk <= 0:
        raise ValueError("unsupported mode/chunk")
    ns = f"E1052Session3beb.Row{args.packet}"
    prefix = f"lemmas.E1052Session3beb.Row{args.packet}"
    cursors, done = [], None
    for line in args.cursors.read_text().splitlines():
        fields = line.split("\t")
        if fields[0] == "CURSOR":
            if len(fields) != 3 or int(fields[1]) != len(cursors):
                raise ValueError("nonconsecutive cursor witnesses")
            if not re.fullmatch(r"[0-9, ()\[\]⟨⟩a-z]+", fields[2]):
                raise ValueError("unexpected cursor characters")
            cursors.append(fields[2])
        elif fields[0] == "DONE":
            if len(fields) != 2 or done is not None:
                raise ValueError("invalid completion")
            done = int(fields[1])
        elif line.strip():
            raise ValueError("unexpected generator output")
    if done is None or done != len(cursors) - 1 or cursors[-1] != "([], 0)":
        raise ValueError("incomplete trace")
    credit = (f"/-! Exact original row{args.packet}.\n"
              "Original search/certificates: Witeg/d425/324f/ced9 and inherited contributors.\n"
              "Residual composition/adapter: sess-20261211-2242-f2f3.\n"
              "Literal segmentation: sess-20261214-0600-3beb.\n-/\n\n")
    opened = f"namespace {ns}\nopen WitegForest H3ResidualF2f3 H3SegmentedF2f3\n\n"
    options = "set_option maxRecDepth 100000\nset_option maxHeartbeats 30000000\n\n"
    data = "import lemmas.H3SegmentedF2f3.Adapter\n\n" + credit + opened
    data += f"def cell : Nat := {cell}\n\ndef cut : Nat := 2 ^ (cell % 128)\n\n"
    data += "".join(f"def cursor{i:03d} : Cursor := {c}\n\n" for i,c in enumerate(cursors))
    data += (f"def denote (cursor : Cursor) : Option Nat :=\n"
             f"  residual WitegSingleExceptions.filter\n"
             f"    (WitegRawTerminals.valueAt (makeConfig {base} 53 .{mode}).tailCap\n"
             f"      (WitegDyadicFast.fastTable {base} 53 cut))\n"
             f"    (makeConfig {base} 53 .{mode}) cursor.1 cursor.2\n\nend {ns}\n")
    outputs = [write_new(args.source_dir / "Data.lean", data)]
    initial = f"import {prefix}.Data\n\n" + credit + opened + options
    initial += ("theorem expanded : WitegNumericInstructions.expand (cell >>> 7) = cursor000.2 := by\n"
                f"  decide +kernel\n\nend {ns}\n")
    outputs.append(write_new(args.source_dir / "Initial.lean", initial))
    for i in range(done):
        a, b = f"cursor{i:03d}", f"cursor{i+1:03d}"
        text = f"import {prefix}.Data\n\n" + credit + opened + options
        text += (f"theorem segment{i:03d} :\n"
                 f"    checkSegment WitegSingleExceptions.filter {base} 53 .{mode}\n"
                 f"      cut {args.chunk} {a} {b} = true := by\n  decide +kernel\n\n"
                 f"theorem residual{i:03d} : denote {a} = denote {b} :=\n"
                 f"  checkSegment_preserves_residual WitegSingleExceptions.filter {base} 53 .{mode}\n"
                 f"    cut {args.chunk} {a} {b} segment{i:03d}\n\nend {ns}\n")
        outputs.append(write_new(args.source_dir / f"Segment{i:03d}.lean", text))
    expression = f"(show denote cursor{done:03d} = some 0 from rfl)"
    for i in reversed(range(done)):
        expression = f"residual{i:03d}.trans ({expression})"
    assembly = f"import {prefix}.Initial\n"
    assembly += "".join(f"import {prefix}.Segment{i:03d}\n" for i in range(done))
    assembly += "\n" + credit + opened + options
    assembly += f"theorem complete : denote cursor000 = some 0 :=\n  {expression}\n\nend {ns}\n\n"
    original = row["theorem"].rsplit(".",1)[0]
    j = row["original_index"]
    assembly += f"namespace {original}\nopen WitegForest WitegNumericInstructions WitegRejectedCover {ns}\n\n" + options
    assembly += (f"theorem position : {mode}Rows[{j}]? = some {base} ∧\n"
                 f"    {mode}Cells[{j}]? = some {cell} := by\n  decide +kernel\n\n"
                 f"theorem accepted : test .{mode} {base} {cell} = true := by\n"
                 f"  apply H3ResidualF2f3.test_of_residual .{mode} {base} {cell}\n"
                 + "  · decide +kernel\n"*4 +
                 f"  · change H3ResidualF2f3.residual WitegSingleExceptions.filter\n"
                 f"      (WitegRawTerminals.valueAt (makeConfig {base} 53 .{mode}).tailCap\n"
                 f"        (WitegDyadicFast.fastTable {base} 53 cut))\n"
                 f"      (makeConfig {base} 53 .{mode})\n"
                 "      [(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]\n"
                 "      (expand (cell >>> 7)) = some 0\n"
                 "    rw [expanded]\n    exact complete\n\n"
                 f"theorem closed : (searchMode {base} 53 .{mode}).unresolved = 0 :=\n"
                 f"  single _ _ _ accepted\n\nend {original}\n")
    outputs.append(write_new(args.source_dir / "Assembly.lean", assembly))
    audit = (f"import {prefix}.Assembly\n\nopen WitegForest WitegNumericInstructions WitegRejectedCover\n\n"
             f"example : {mode}Rows[{j}]? = some {base} ∧\n"
             f"    {mode}Cells[{j}]? = some {cell} :=\n  {original}.position\n\n"
             f"example : test .{mode} {base} {cell} = true :=\n  {original}.accepted\n\n"
             f"example : (searchMode {base} 53 .{mode}).unresolved = 0 :=\n  {original}.closed\n\n"
             + "".join(f"#print axioms {original}.{name}\n" for name in ("position","accepted","closed")))
    outputs.append(write_new(args.evidence_dir / "Contracts.lean", audit))
    manifest = {"session_id":"sess-20261214-0600-3beb", "source_commit":selection["source_commit"],
                "packet":selected, "chunk_actions":args.chunk, "segment_count":done,
                "generator_stdout_sha256":hashlib.sha256(args.cursors.read_bytes()).hexdigest(),
                "files":outputs, "proof_status":"UNVERIFIED_GENERATED_CANDIDATES"}
    write_new(args.evidence_dir / "generated-manifest.json", json.dumps(manifest,indent=2)+"\n")
    print(json.dumps({"packet":args.packet,"segments":done,"source_files":len(outputs),
                      "source_bytes":sum(f["bytes"] for f in outputs)},indent=2))


if __name__ == "__main__":
    main()
