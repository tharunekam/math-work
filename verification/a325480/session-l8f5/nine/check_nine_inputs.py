"""Authenticate immutable A325480 seed 26--34 inputs and exact source interfaces.

This program never runs Lean, regenerates proof words, or asserts a kernel
verdict. Decoder records are authenticated historical readbacks, not a new
decoder execution. Optional generated Lean audits remain uncompiled inputs.
"""
import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path
import re
import tarfile

SESSION = "sess-20261211-2248-l8f5"
SOURCE_COMMIT = "3bed1dbadc6ec468e6c40bdaed322240e51f0047"
ORIGINAL_WORKER = "09832ac96c2a434832747c8c992aa26eee8cfcbe"
PREFIX = "research/oeis-a325480/adaptive-width36-d20f94/seeds/"
INVENTORY_SHA256 = "a70d30cbd9b858376b3f0ebfe16cf9285446bd75f4bdf8b258285dad0584c511"
PINS_SHA256 = "0b4209152eed6db71459dfba8ea384c5ab8eaef2d1c59ea4b46f00d01d74b998"
EMPTY = {32: [(35, 36)], 33: [(33, 34)], 34: [(34, 36)]}
IMPORT = re.compile(r"^import ([A-Za-z][A-Za-z0-9_.]*)$", re.M)
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def need(condition, message):
    if not condition:
        raise ValueError(message)


def original_empty_source(namespace):
    return f"""import Owner36CofactorOracle
namespace {namespace}
namespace Owner36FullChecks

def packedOracle : Owner36Mask.Oracle where
  shape := fun _ _ => []
  rankFields := fun _ _ => (0, 0)
  multiplier := fun _ _ => 0
  normalize := fun _ _ _ => none
  failure := fun _ _ _ _ _ _ _ _ => none

theorem allAuthentic : Owner36Mask.Authentic packedOracle where
  normal := fun _ _ _ _ _ hit => nomatch hit
  single := fun _ _ _ _ _ _ hit => nomatch hit
  pair := fun _ _ _ _ _ _ _ _ _ _ hit => nomatch hit

end Owner36FullChecks

end {namespace}
"""


def audit_source(seed, groups):
    namespace = f"NineSeedsL8f5Audit.Seed{seed}"
    lines = [f"import Owner36AdaptiveSeed{seed}", "",
             "/-! Independent exact interfaces for the immutable registered adaptive results.",
             f"Review session {SESSION}. No LookupSource instance is provided.",
             "Original certificates are W9061626 inputs reconstructed by d20f94. -/", "",
             f"namespace {namespace}", "open A325480Modular.AnchorCertificate",
             "open private A325480Modular.checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2", ""]
    names = []
    for i, group in enumerate(groups):
        owner = group["data"].removesuffix("Data") + ".Owner36FullChecks"
        lo, hi = group["lo"], group["hi"]
        alias = f"span_{i:02d}"
        names.append(alias)
        lines += [f"theorem authentic_{i:02d} : Owner36Mask.Authentic {owner}.packedOracle := {owner}.allAuthentic",
                  f"theorem {alias} : Covered {seed} {lo} {hi} := adaptive_{seed}_span_{lo}_{hi}",
                  f"#print axioms authentic_{i:02d}", f"#print axioms {alias}", ""]
    expression = names[0]
    for name in names[1:]:
        expression = f"combineBlocks ({expression}) {name}"
    lines += [f"theorem all_offsets : Covered {seed} 0 71 := {expression}",
              f"theorem exact_seed : A325480Modular.checkOwnerSeed 36 {seed} = true := seed_of all_offsets",
              f"theorem original_assembly : A325480Modular.checkOwnerSeed 36 {seed} = true := checkedAdaptiveSeed{seed}",
              "#print axioms all_offsets", "#print axioms exact_seed", "#print axioms original_assembly",
              f"end {namespace}", ""]
    return "\n".join(lines)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("inputs", type=Path)
    cli.add_argument("--inventory", type=Path, required=True)
    cli.add_argument("--audit-dir", type=Path)
    args = cli.parse_args()
    inventory_bytes = args.inventory.read_bytes()
    need(sha(inventory_bytes) == INVENTORY_SHA256, "Recovery inventory identity differs")
    inventory = json.loads(inventory_bytes)
    need(inventory["commit"] == SOURCE_COMMIT and inventory["prefix"] == PREFIX, "Wrong recovery source")
    for record in inventory["records"]:
        data = (args.inputs / record["path"]).read_bytes()
        need(len(data) == record["bytes"] and sha(data) == record["sha256"] and git_blob(data) == record["git_blob"],
             "Pinned recovery differs: " + record["path"])
    pins_bytes = (args.inputs / "nine-pins.json").read_bytes()
    need(sha(pins_bytes) == PINS_SHA256, "Nine-seed pins identity differs")
    pins = json.loads(pins_bytes)["seeds"]
    need([p["seed"] for p in pins] == list(range(26, 35)), "Wrong seed inventory")
    results = []
    all_modules = set()
    for pin in pins:
        seed = pin["seed"]
        folder = args.inputs / f"seed-{seed}"
        manifest_bytes = (folder / f"adaptive-seed-{seed}.json").read_bytes()
        archive_bytes = (folder / f"adaptive-seed-{seed}.tar.gz").read_bytes()
        need(sha(manifest_bytes) == pin["manifest_sha256"], f"Manifest differs for {seed}")
        need(sha(archive_bytes) == pin["canonical_gzip_sha256"], f"Archive differs for {seed}")
        tar_bytes = gzip.decompress(archive_bytes)
        need(sha(tar_bytes) == pin["uncompressed_tar_sha256"], f"Tar payload differs for {seed}")
        manifest = json.loads(manifest_bytes)
        need(manifest["seed"] == seed and manifest["archive_sha256"] == pin["canonical_gzip_sha256"], "Inconsistent manifest")
        groups = manifest["groups"]
        need(len(groups) == pin["groups"] and len(manifest["modules"]) == pin["source_files"] == 2 * len(groups) + 1,
             "Wrong module/group dimensions")
        need(manifest["nodes"] == pin["nodes"] == sum(g["nodes"] for g in groups), "Wrong node total")
        modules = {}
        records = []
        with tarfile.open(fileobj=io.BytesIO(tar_bytes), mode="r:") as tar:
            for member in tar:
                need(member.isfile() and re.fullmatch(r"Owner36[A-Za-z0-9_]+\.lean", member.name), "Unexpected archive member")
                module = member.name[:-5]
                need(module not in modules and module in manifest["modules"] and module not in all_modules,
                     "Duplicate or unknown module")
                data = tar.extractfile(member).read()
                need(sha(data) == manifest["modules"][module], "Module identity differs: " + module)
                source = data.decode()
                need(not FORBIDDEN.search(source), "Forbidden token in " + module)
                modules[module] = source
                all_modules.add(module)
                records.append({"module": module, "bytes": len(data), "sha256": sha(data), "git_blob": git_blob(data)})
        need(set(modules) == set(manifest["modules"]), "Incomplete archive inventory")
        readback = json.loads((folder / "readback.json").read_bytes())
        decoder_bytes = (folder / "registered-decoder.json").read_bytes()
        decoder = json.loads(decoder_bytes)
        need(readback["verified_source_sha256"] == manifest["modules"], "Historical source readback differs")
        need(readback["commit"] == ORIGINAL_WORKER and readback["seed"] == seed, "Wrong historical worker/seed")
        need(sha(decoder_bytes) == readback["registered_decoder_receipt_sha256"], "Historical decoder receipt differs")
        need(decoder["lookup_blocks_git_blob"] == "dced5f3d5e0c359857b6576e87dff12fd60f90c4" and
             decoder["lookup_blocks_sha256"] == "ab19e61c8d00c4adaeb8b624b189dd225719a6181565e2f67985bab967bb00d2",
             "Decoder helper identity differs")
        need(decoder["decoded_offsets"] == 71 and decoder["decoded_nodes"] == pin["nodes"], "Historical decoder dimensions differ")
        decoded = decoder["per_offset"]
        need([r["offset"] for r in decoded] == list(range(71)) and sum(r["nodes"] for r in decoded) == pin["nodes"],
             "Historical per-offset inventory differs")
        position = 0
        group_records = []
        offsets = []
        empty_groups = []
        expected_modules = {f"Owner36AdaptiveSeed{seed}"}
        for index, group in enumerate(groups):
            lo, hi = group["lo"], group["hi"]
            need(lo == position < hi <= 71, "Gap/overlap in group coverage")
            position = hi
            stem = f"Owner36Adaptive{seed}G{index:02d}"
            need(group["data"] == stem + "Data" and group["result"] == stem + "Result", "Incorrect group module naming")
            expected_modules.update([group["data"], group["result"]])
            data, source = modules[group["data"]], modules[group["result"]]
            need(IMPORT.findall(data) == ["Owner36CofactorOracle"], "Wrong data import")
            need(IMPORT.findall(source) == [group["data"], "Owner36LookupBlocks"], "Wrong result imports")
            need(f"namespace {stem}\n" in data and "namespace Owner36FullChecks\n" in data, "Wrong data namespaces")
            need(re.search(r"^theorem allAuthentic : (?:Owner36Mask\.)?Authentic packedOracle (?:where|:=)", data, re.M),
                 "Authenticity theorem has missing/extra hypotheses")
            owner = stem + ".Owner36FullChecks"
            instance = f"local instance : LookupSource := ⟨{owner}.packedOracle, {owner}.allAuthentic⟩"
            need(instance in source and "namespace A325480Modular.AnchorCertificate\n" in source,
                 "Wrong local lookup instance or result namespace")
            pattern = (r"private theorem adaptive_(\d+)_(\d+) : Covered (\d+) (\d+) (\d+) :=\s*"
                       r"block_of \(code := (0x[0-9a-f]+)\) \(by decide \+kernel\)")
            leaves = re.findall(pattern, source)
            need(len(leaves) == hi - lo, "Wrong number or form of offset proofs")
            for offset, leaf in zip(range(lo, hi), leaves):
                a, b, c, d, e, literal = leaf
                need(tuple(map(int, (a, b, c, d, e))) == (seed, offset, seed, offset, offset + 1), "Wrong offset theorem signature")
                need(sha(literal.encode()) == decoded[offset]["lean_literal_sha256"], "Proof word differs from historical decoder input")
                offsets.append({"offset": offset, "expected_type": f"A325480Modular.AnchorCertificate.Covered {seed} {offset} {offset+1}",
                                "proof_word_sha256": sha(literal.encode()), "nodes_from_historical_decoder": decoded[offset]["nodes"]})
            need(sum(decoded[i]["nodes"] for i in range(lo, hi)) == group["nodes"], "Group nodes disagree with original decoder")
            result = f"adaptive_{seed}_span_{lo}_{hi}"
            signature = f"theorem {result} : Covered {seed} {lo} {hi} :="
            need(source.count(signature) == 1, "Wrong public result signature")
            body = source.split(signature)[1].split("#print")[0].strip()
            references = re.findall(r"adaptive_\d+_\d+\b", body)
            need(references == [f"adaptive_{seed}_{n}" for n in range(lo, hi)], "Public span does not use each original offset once")
            if group["nodes"] == 0:
                need(data == original_empty_source(stem), "Empty oracle source differs")
                need(all(leaf[-1] == "0x0" for leaf in leaves), "Nonzero empty-group proof word")
                need(all(n - 35 in (seed - 35, 0) for n in range(lo, hi)), "Empty group has a nonrepeated first offset")
                empty_groups.append((lo, hi))
            group_records.append({"index": index, "lo": lo, "hi": hi, "nodes": group["nodes"],
                                  "data": group["data"], "result": group["result"], "result_imports": IMPORT.findall(source),
                                  "authentic_declaration": owner + ".allAuthentic",
                                  "authentic_expected_type": "Owner36Mask.Authentic " + owner + ".packedOracle",
                                  "result_declaration": "A325480Modular.AnchorCertificate." + result,
                                  "result_expected_type": f"A325480Modular.AnchorCertificate.Covered {seed} {lo} {hi}"})
        need(position == 71 and [r["offset"] for r in offsets] == list(range(71)), "Incomplete seed coverage")
        need(empty_groups == EMPTY.get(seed, []), "Empty groups differ from pinned design")
        need(expected_modules == set(modules), "Archive contains unrelated/missing modules")
        assembly = modules[f"Owner36AdaptiveSeed{seed}"]
        imports = IMPORT.findall(assembly)
        need(imports == [g["result"] for g in groups], "Assembly imports differ from complete ordered result set")
        need("namespace A325480Modular.AnchorCertificate\n" in assembly and
             "open private checkOwnerSeed from OMAReductions.R_oeis_a325480_R1_H3_R2\n" in assembly, "Wrong assembly namespace/private origin")
        signature = f"theorem checkedAdaptiveSeed{seed} : checkOwnerSeed 36 {seed} = true :="
        need(assembly.count(signature) == 1, "Wrong final seed theorem signature")
        body = assembly.split(signature)[1].split("#print")[0].strip()
        need(body.startswith("seed_of ") and re.findall(r"adaptive_\d+_span_\d+_\d+", body) ==
             [f"adaptive_{seed}_span_{g['lo']}_{g['hi']}" for g in groups], "Assembly omits/repeats a public span")
        audit = audit_source(seed, groups)
        if args.audit_dir:
            args.audit_dir.mkdir(parents=True, exist_ok=True)
            (args.audit_dir / f"NineSeedL8f5Audit{seed}.lean").write_text(audit)
        results.append({"seed": seed, "archive_sha256": sha(archive_bytes), "tar_sha256": sha(tar_bytes),
                        "manifest_sha256": sha(manifest_bytes), "source_modules": len(modules),
                        "source_bytes": sum(r["bytes"] for r in records), "nodes": pin["nodes"],
                        "group_count": len(groups), "offset_count": len(offsets), "empty_groups": empty_groups,
                        "modules": records, "groups": group_records, "offsets": offsets,
                        "assembly_imports": imports,
                        "assembly_declaration": f"A325480Modular.AnchorCertificate.checkedAdaptiveSeed{seed}",
                        "assembly_expected_type": f"A325480Modular.checkOwnerSeed 36 {seed} = true",
                        "generated_audit_sha256": sha(audit.encode()), "lean_verdict": None})
    totals = {k: sum(r[k] for r in results) for k in ("source_modules", "source_bytes", "nodes", "group_count", "offset_count")}
    need(totals == {"source_modules": 641, "source_bytes": 18779294, "nodes": 108805, "group_count": 316, "offset_count": 639},
         "Nine-seed totals differ")
    print(json.dumps({"status": "STATIC_INPUTS_MATCH", "session": SESSION, "source_commit": SOURCE_COMMIT,
                      "original_worker_commit": ORIGINAL_WORKER, "pins_sha256": PINS_SHA256,
                      "recovery_inventory_sha256": INVENTORY_SHA256, "authenticated_input_files": len(inventory["records"]),
                      "totals": totals, "seeds": results, "decoder_reexecuted": False, "lean_verdict": None}, indent=2) + "\n", end="")


if __name__ == "__main__":
    main()
