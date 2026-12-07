"""Build the complete H2 Lean proof from the individually replayable packets."""
from pathlib import Path
import argparse
import base64
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "global-resolution"
TARGET = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
EXPECTED = "744cbdf1d49749c7c495bf31b264a9515e02dbf82b7a363276dfd015f6a165db"


def strip_imports(name):
    lines = (HERE / name).read_text().splitlines(keepends=True)
    return "".join(line for line in lines if not line.startswith("import ")).lstrip()


def encoded_rows(data, count, start):
    at = 0
    rows = []
    for row in range(count):
        if at + 2 > len(data):
            raise ValueError("Missing row header")
        parents, weakened = data[at:at+2]
        at += 2
        if not parents or at + 2*(parents+weakened) > len(data):
            raise ValueError("Invalid row header")
        words = [int.from_bytes(data[q:q+2], "little")
                 for q in range(at, at + 2*(parents+weakened), 2)]
        at += 2*(parents+weakened)
        value = 1
        for word in reversed(words[:parents]):
            index = word-1
            if not 0 <= index < min(start+row, 32768):
                raise ValueError("Invalid parent index")
            value = (value << 15) + index
        for literal in reversed(words[parents:]):
            if not 2 <= literal <= 3851:
                raise ValueError("Invalid weakening literal")
            value = (value << 12) + literal
        rows.append(hex((value << 8) + weakened))
    if at != len(data):
        raise ValueError("Trailing row bytes")
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--modular", action="store_true",
                        help="import PacketReplay from its built development module")
    parser.add_argument("--eval-only", action="store_true",
                        help="evaluate the full numeric check as a development measurement")
    args = parser.parse_args()
    manifest = json.loads((DATA / "manifest.json").read_text())
    if not manifest["finished"] or manifest["processed"] != 990:
        raise ValueError("Incomplete manifest")
    if args.modular:
        sections = ["import PacketReplay\n"]
    else:
        sections = [(HERE / "SemanticBridge.lean").read_text(),
                    *(strip_imports(f) for f in
                      ("Resolution.lean", "Atoms.lean", "Base.lean", "PacketReplay.lean"))]
    sections.extend(["set_option maxHeartbeats 0", "set_option maxRecDepth 131072",
                     "namespace OMA.E107ReachNumerics", "open Fleet107"])
    digest = hashlib.sha256()
    names = []
    row_count = 0
    last = None
    for part in manifest["parts"]:
        index = json.loads((DATA / part).read_text())
        raw = b"".join(base64.b64decode((DATA / p).read_text().strip(), validate=True)
                       for p in index["chunks"])
        digest.update(raw)
        at = 0
        for info in index["packets"]:
            if last is not None or info["base"] != 26849 + len(names):
                raise ValueError("Unexpected packet ordering")
            end = at + info["bytes"]
            start = info["base"]
            rows = encoded_rows(raw[at:end], info["rows"], start)
            at = end
            if len(rows) + start > 32768 or not rows:
                raise ValueError("Tree depth exceeded")
            packet = "p" + str(len(names))
            blocks = []
            for j in range(0, len(rows), 48):
                block = packet + "b" + str(j//48)
                sections.append(f"private def {block} : List Nat := [\n" +
                                ",\n".join(rows[j:j+48]) + "]")
                blocks.append(block)
            if info["j"] == -1:
                if info["clause"]:
                    raise ValueError("Nonempty final clause")
                last = start
            sections.append(f"private def {packet} : PacketSteps := " +
                            f"⟨{start}, {start+len(rows)-1}, [" + ",".join(blocks) + "]⟩")
            row_count += len(rows)
            names.append(packet)
        if at != len(raw):
            raise ValueError("Trailing packet bytes")
    if (last, len(names), row_count, digest.hexdigest()) != (27768, 920, 105818, EXPECTED):
        raise ValueError("Wrong final certificate dimensions or digest")
    sections.append("private def certificate : List PacketSteps := [\n" +
                    ",\n".join(names) + "]")
    if args.eval_only:
        sections.append(f"#eval decide (h2Result certificate {last} = empty)")
    else:
        sections.append(f"theorem final_empty : h2Result certificate {last} = empty := by\n  decide +kernel")
        sections.append("end OMA.E107ReachNumerics")
        sections.append("open OMA.E107ReachNumerics in\ntheorem OMA.solution : " +
                        "OMA.R_" + TARGET.rsplit(".",1)[0].replace(".","_") + ".H2 := by\n" +
                        "  exact OMA.E107ReachCNF.target_of_invalid_base " +
                        "(Fleet107.h2Refutation _ _ final_empty)")
    if args.eval_only:
        sections.append("end OMA.E107ReachNumerics")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    text = "\n\n".join(sections) + "\n"
    args.output.write_text(text)
    print(json.dumps({"rows": row_count, "source_bytes": len(text.encode()),
                      "payload_sha256": digest.hexdigest(), "evaluation_only": args.eval_only}))


if __name__ == "__main__":
    main()
