"""Extract the actual numerical modules from the complete public graph packet for a joint Lean replay."""
import argparse
import hashlib
import json
from pathlib import Path
from split_checked_case import generate


def extract(worker, output, *, split=False):
    manifest = json.loads((worker / "checker/direct-packet.json").read_bytes())
    output.mkdir(parents=True, exist_ok=True)
    records = []
    for distance in range(2, 10):
        case, = [entry for entry in manifest["cases"] if entry["role"] == f"direct distance {distance}"]
        raw = (worker / case["source"]).read_bytes()
        if hashlib.sha256(raw).hexdigest() != case["sha256"] or len(raw) != case["bytes"]:
            raise ValueError(f"changed standalone source for distance {distance}")
        module = f"LocalDistance{distance}"
        tag = "Erdos64BoundedCycles." + module
        text = raw.decode()
        start = text.index("namespace " + tag + "\n")
        stop = text.index("end " + tag + "\n", start) + len("end " + tag + "\n")
        numerical = text[start:stop].replace("Erdos64BoundedCycles", "W402")
        dependencies = "RanklessLocal" if "decodeRanklessCell 21 i" in numerical else "SaturatedLocal"
        path = output / (module + ".lean")
        path.write_text("import " + dependencies + "\n\n" + numerical)
        row = {"distance": distance, "source": case["source"], "sha256": case["sha256"],
               "module": module, "encoding": dependencies,
               "extracted_sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
        if split:
            row["arithmetic"] = generate(path, output / f"{module}-shards")
        records.append(row)
    target = manifest["original_step"]
    parent, child = target.rsplit(".H", 1)
    namespace = "R_" + parent.replace(".", "_")
    anchored = "\n".join([f"import OMAReductions.{namespace}", "import CompleteDirect", "",
                          f"theorem OMA.solution : OMA.{namespace}.H{child} :=",
                          "  W402.complete_by_direct_distances", "",
                          "#print axioms OMA.solution", ""])
    (output / "ExactOriginal.lean").write_text(anchored)
    (output / "CompleteDirect.lean").write_bytes((worker / "lean/CompleteDirect.lean").read_bytes())
    (output / "source-manifest.json").write_text(json.dumps(records, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--split", action="store_true")
    args = parser.parse_args()
    extract(args.worker.resolve(), args.output.resolve(), split=args.split)
