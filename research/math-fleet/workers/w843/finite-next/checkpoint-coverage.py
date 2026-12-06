"""Generate an aligned finite coverage certificate, check both integer replays and archive each verified phase."""
from argparse import ArgumentParser
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
WORKER = HERE.parent


def module(name, path):
    spec = spec_from_file_location(name, path)
    result = module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def capture(command, destination):
    with destination.open("wb") as out:
        subprocess.run(list(map(str, command)), stdout=out, check=True)


def main():
    parser = ArgumentParser()
    parser.add_argument("cutoff", type=int)
    parser.add_argument("output", type=Path)
    parser.add_argument("--publish", action="store_true")
    args = parser.parse_args()
    cutoff = args.cutoff
    folder = "finite" + str(cutoff)
    inputs = WORKER / folder
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    witness_file = inputs / f"witness{cutoff}.json"
    witness = json.loads(witness_file.read_bytes())
    if witness["cutoff"] != cutoff or witness["primes"][-1] != cutoff:
        raise ValueError("incorrect prime cutoff")
    length = witness["length"] + 1
    capture(["node", HERE / "plan-alignments.mjs", witness_file], out / "alignment.json")
    if (out / "alignment.json").read_bytes() != (inputs / "alignment.json").read_bytes():
        raise ValueError("the grounded alignment plan did not reproduce")
    plan = json.loads((out / "alignment.json").read_bytes())
    labels = [str(b) + str(c) for b in range(3) for c in range(5)]
    maps = {item["target"]: item for item in plan["translations"]}
    represented = plan["representatives"]
    if sorted([*represented, *maps]) != labels or len(maps) != len(plan["translations"]):
        raise ValueError("the 15 normalized phases are not partitioned exactly")
    archive = module("archive_worker_receipt", WORKER / "operations/archive_worker_receipt.py")
    transport = module("assemble_transport", HERE / "assemble-transport.py").transport
    generator = WORKER / "finite109/rapid/generate-profile.mjs"
    source_ids = {
        str(path.relative_to(WORKER)): sha256(path.read_bytes()).hexdigest()
        for path in (generator, HERE / "replay-pair.mjs", witness_file, inputs / "alignment.json")
    }

    def publish(path, note):
        if args.publish:
            relative = path.relative_to(out)
            dest = "research/math-fleet/workers/w843/" + folder + "/" + str(relative)
            result = archive.preserve(path.read_bytes(), {"cutoff": cutoff}, dest, note)
            print("Archived", relative, result["head"], flush=True)

    entries = []
    for label in represented:
        path = out / "profiles" / (label + ".json")
        path.parent.mkdir(exist_ok=True)
        capture(["node", generator, cutoff, length, *label], path)
        raw = path.read_bytes()
        row = json.loads(raw)
        if row["profile"] != [0, int(label[0]), int(label[1])]:
            raise ValueError("the generator returned a different normalized phase")
        single = out / "single.json"
        single.write_bytes(b'{"cutoff":' + str(cutoff).encode() + b',"length":'
                           + str(length).encode() + b',"profiles":[' + raw.strip() + b']}\n')
        output = out / "phase-replay.json"
        capture(["node", HERE / "replay-pair.mjs", single, witness_file, "--single-profile"], output)
        receipt = json.loads(output.read_bytes())
        if receipt["verified_profile"] != row["profile"] or receipt["complete_upper_bound"] is not False:
            raise ValueError("the phase replay contract changed")
        entry = {"label": label, "sha256": sha256(raw).hexdigest(),
                 "bytes": len(raw), "leaves": receipt["proof"]["leaves"]}
        receipt.update(entry, source_sha256=source_ids)
        receipt_path = out / "receipts" / (label + ".json")
        write_json(receipt_path, receipt)
        publish(path, f"Erdos687 W843: preserve {entry['leaves']} validated cutoff-{cutoff} leaves at phase {label}")
        publish(receipt_path, f"Erdos687 W843: bind the cutoff-{cutoff} phase {label} to independently checked integer margins")
        entries.append(entry)

    expanded = out / "expanded.json"
    with expanded.open("wb") as stream:
        stream.write(b'{"cutoff":' + str(cutoff).encode() + b',"length":' + str(length).encode() + b',"profiles":[')
        for index, label in enumerate(labels):
            move = maps.get(label)
            key = move["source"] if move else label
            entry = next(x for x in entries if x["label"] == key)
            raw = (out / "profiles" / (key + ".json")).read_bytes()
            if sha256(raw).hexdigest() != entry["sha256"] or len(raw) != entry["bytes"]:
                raise ValueError("a verified representative changed")
            row = json.loads(raw)
            if move:
                row = {"profile": [0, int(label[0]), int(label[1])],
                       "tree": transport(row["tree"], move["sign"], move["shift"], length)}
            if index:
                stream.write(b",")
            stream.write(json.dumps(row, separators=(",", ":")).encode())
        stream.write(b"]}\n")
    verified = out / f"verified{cutoff}-bigint.json"
    integers = out / "integer-replay.json"
    capture(["node", HERE / "replay-pair.mjs", expanded, witness_file], verified)
    capture([sys.executable, "-I", HERE / "replay-pair.py", expanded, witness_file], integers)
    js, py = (json.loads(path.read_bytes()) for path in (verified, integers))
    js["primorial"] = int(js["primorial"])
    js["consecutive_units"] = list(map(int, js["consecutive_units"]))
    digest = py.pop("certificate_sha256")
    if py != js or digest != sha256(expanded.read_bytes()).hexdigest():
        raise ValueError("BigInt and independent Python integer checks disagree")
    manifest = {"cutoff": cutoff, "length": length, "representatives": entries,
                "explicit_leaves": sum(x["leaves"] for x in entries),
                "expanded_leaves": js["proof"]["leaves"], "expanded_bytes": expanded.stat().st_size,
                "expanded_sha256": digest, "transported_profiles": len(maps),
                "checked_prime_residue_identities": plan["verified_residue_identities"]}
    write_json(out / "manifest.json", manifest)
    rebuilt = out / "rebuilt.json"
    subprocess.run([sys.executable, "-I", HERE / "assemble-transport.py", out / "manifest.json",
                    out / "alignment.json", rebuilt], check=True)
    if rebuilt.read_bytes() != expanded.read_bytes():
        raise ValueError("independent manifest decoder disagrees")
    rebuilt.unlink()
    publish(verified, f"Erdos687 W843: verify all {manifest['expanded_leaves']} expanded cutoff-{cutoff} leaves")
    publish(integers, f"Erdos687 W843: confirm cutoff {cutoff} using independent Python integer arithmetic")
    publish(out / "manifest.json", f"Erdos687 W843: seal all 15 normalized cutoff-{cutoff} phases against the complete certificate digest")
    (out / "single.json").unlink()
    (out / "phase-replay.json").unlink()
    print(json.dumps(manifest, indent=2), flush=True)


if __name__ == "__main__":
    main()
