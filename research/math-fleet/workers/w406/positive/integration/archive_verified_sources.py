"""Archive every exact Lean source in the successful W406 finite-43 dependency graph."""
import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path
import sys
import tarfile

WORKER = Path("research/math-fleet/workers/w406/positive")
RECEIPT_BLOB = "beadf4107f31abaa6aff3f802608e64c57d899de"
FINAL_SHA = "f17eb454fc6b2ff7ff20d8fd9470b852c715dd16dd3959b4f19edededf30efa9"


def main(work, receipt, output):
    sys.path.insert(0, str(work / "work" / WORKER / "integration"))
    from final_native import artifact
    from stage_boundaries import assemble

    raw = receipt.read_bytes()
    if hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() != RECEIPT_BLOB:
        raise ValueError("The final kernel receipt differs")
    report = json.loads(raw)
    summary = report["summary"]
    if (summary["status"], summary["selected_modules"], summary["checked_final"]["sha256"]) != (
            "REGISTERED_THEOREM_KERNEL_VERIFIED", 3060, FINAL_SHA):
        raise ValueError("Unexpected registered theorem")
    folder = work / "source-inputs"
    folder.mkdir()
    native = work / "native"
    inputs = [dict(row, zip=str(artifact(folder, row["artifact_id"], row["sha256"])))
              for row in report["artifact_inputs"]]
    graph = assemble(native, inputs, None)
    if not graph["source_complete"] or len(graph["reflected_roots_from_source"]) != 113:
        raise ValueError("The full boundary sources are required")
    expected = {row["name"].replace(".", "/") + ".lean": row["sha256"]
                for row in report["registered"]["modules"]}
    for olean, row in report["cache"]["retained_from_native_evidence"].items():
        path = olean.removesuffix(".olean") + ".lean"
        if path in expected:
            raise ValueError("Overlapping compiled source " + path)
        expected[path] = row["source_sha256"]
    if len(expected) != summary["selected_modules"]:
        raise ValueError("The final checked graph is incomplete")
    output.mkdir(parents=True, exist_ok=True)
    name = "registered-sources-47608470299.tar.gz"
    destination = output / name
    source_bytes = 0
    with destination.open("wb") as sink, gzip.GzipFile(filename="", mode="wb", fileobj=sink, mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.USTAR_FORMAT) as archive:
            for member, digest in sorted(expected.items()):
                path = Path(member)
                if path.is_absolute() or ".." in path.parts or path.parts[0] != "MathFleet":
                    raise ValueError("Invalid Lean source name")
                data = (native / path).read_bytes()
                if hashlib.sha256(data).hexdigest() != digest:
                    raise ValueError("Kernel source mismatch for " + member)
                info = tarfile.TarInfo(member)
                info.size = len(data)
                info.mode = 0o644
                info.mtime = 0
                archive.addfile(info, io.BytesIO(data))
                source_bytes += len(data)
    found = {}
    with tarfile.open(destination, mode="r:gz") as stream:
        for member in stream:
            if not member.isfile() or member.name in found:
                raise ValueError("Duplicate or non-source tar entry")
            found[member.name] = hashlib.sha256(stream.extractfile(member).read()).hexdigest()
    if found != expected:
        raise ValueError("Archive readback differs from the original verified graph")
    metadata = {"kernel_run": 47608470299, "stock_submission": False,
                "canonical": summary["canonical"], "lean": summary["lean"],
                "worker_source": summary["worker_commit"], "kernel_receipt_blob": RECEIPT_BLOB,
                "final": summary["checked_final"], "modules": len(found),
                "source_bytes": source_bytes, "archive": name, "archive_bytes": destination.stat().st_size,
                "sha256": hashlib.sha256(destination.read_bytes()).hexdigest()}
    (output / "registered-sources-47608470299.json").write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(metadata), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workspace", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    main(args.workspace.resolve(), args.receipt.resolve(), args.output.resolve())
