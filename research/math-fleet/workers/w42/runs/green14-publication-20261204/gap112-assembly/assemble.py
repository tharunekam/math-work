"""Reconstruct the complete gap-112 proof from its immutable Lean sources."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def write_module(output, module, data):
    path = output.joinpath(*module.split(".")).with_suffix(".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def reduction_module(path):
    return "OMAReductions.R_" + Path(path).stem.replace(".", "_")


def assemble(archive, canonical, graph, request, output):
    records = {row["seq"]: dict(row) for row in graph["files"]}
    require(len(records) == 73, "Wrong recovered file count")
    for anchor in graph["preexisting_anchors"]:
        proof = anchor["path"].startswith("proofs/")
        seq = 11176 if proof else 11250
        records[seq] = {**anchor, "sha256": anchor["source_sha256"], "seq": seq,
                        "child_hypothesis_receipts": {} if proof else
                        {"1": 11176, "2": 11232, "3": 11236, "4": 11249}}
    canonical_reductions = [r for r in request["canonical_inputs"] if r["path"].startswith("reductions/")]
    require(len(canonical_reductions) == 5, "Wrong canonical reduction chain")
    for row in canonical_reductions:
        source = subprocess.check_output(["git", "-C", str(canonical), "show",
                                          request["checker_commit"] + ":" + row["path"]])
        require(git_blob(source) == row["git_blob"] and digest(source) == row["sha256"],
                "Canonical ancestor identity differs")
        write_module(output, reduction_module(row["path"]), source)

    theorem_for = {}
    exports = set()
    modules = []
    declarations = []
    leaves = []
    for seq, row in sorted(records.items()):
        path = row["path"]
        raw = (archive / path).read_bytes()
        require(git_blob(raw) == row["git_blob"] and digest(raw) == row["sha256"], path)
        text = raw.decode()
        if path.startswith("proofs/"):
            module = "Green14Leaves.Case" + str(seq)
            declaration = "OMA.Green14Leaf" + str(seq)
            namespace, = re.findall(r"(?m)^namespace (OMA\.\w+)$", text)
            require(namespace not in exports, "Repeated certificate namespace")
            exports.add(namespace)
            expected = "theorem OMA.solution : " + row["target"] + " := "
            require(text.count("OMA.solution") == 1 and text.splitlines()[-1].startswith(expected),
                    "Public alias differs from its checked target")
            generated = text.replace("theorem OMA.solution :", "theorem " + declaration + " :").encode()
            require(generated.replace(declaration.encode() + b" :", b"OMA.solution :") == raw,
                    "Leaf certificate changed during aliasing")
            write_module(output, module, generated)
            leaves.append((seq, module))
            theorem_for[seq] = declaration
        else:
            module = reduction_module(path)
            namespace = "OMA." + module.split(".", 1)[1]
            children = row["child_hypothesis_receipts"]
            indices = sorted(map(int, children))
            require(indices == list(range(1, len(children) + 1)), "Nonconsecutive hypotheses")
            lhs = " → ".join(["H" + str(i) for i in indices] + [row["target"]])
            require("\ntheorem main : " + lhs + " := by\n" in text, "Reduction type differs")
            for i in indices:
                child = records[children[str(i)]]
                require(child["target"] == namespace + ".H" + str(i), "Wrong child type")
                if "prerequisite" in child:
                    require(child["prerequisite"] == {"path": path, "git_blob": row["git_blob"]},
                            "Wrong parent source identity")
            generated = raw
            write_module(output, module, generated)
            theorem_for[seq] = "OMA.Green14Gap112Result" + str(seq) if seq != 11250 else "OMA.Green14Gap112"
            declarations.append((seq, namespace, [children[str(i)] for i in indices]))
        modules.append({"original_receipt": seq, "original_path": path, "original_blob": row["git_blob"],
                        "original_sha256": row["sha256"], "module": module,
                        "module_source_sha256": digest(generated), "target": row["target"]})

    require(len(exports) == 56 and len(declarations) == 19, "Unexpected proof composition")
    assembly = ["import " + module for _, module in leaves] + [
        "", "/-! The complete gap-112 endpoint implication, assembled in child-hypothesis order. -/", ""]
    emitted = {seq for seq, _ in leaves}
    for seq, namespace, children in sorted(declarations, key=lambda r: -records[r[0]]["path"].count(".")):
        require(set(children) <= emitted, "Unproved or cyclic dependency")
        target = records[seq]["target"]
        assembly += ["theorem " + theorem_for[seq] + " : _root_." + target + " :=",
                     "  _root_." + namespace + ".main"]
        assembly.extend("    _root_." + theorem_for[child] for child in children)
        assembly.append("")
        emitted.add(seq)
    require(emitted == set(records), "Incomplete proof")
    assembly += ["example : _root_." + records[11250]["target"] + " := _root_.OMA.Green14Gap112", ""]
    data = "\n".join(assembly).encode()
    write_module(output, "Green14Gap112", data)
    manifest = {"original_signed_submission": graph["original_signed_submission"], "archive": graph["archive"],
                "checker_base": request["checker_commit"], "formal_commit": request["formal_commit"],
                "lean_toolchain": request["runtime"]["lean_toolchain"], "modules": modules,
                "case_proofs": len(leaves), "reductions": len(declarations),
                "canonical_reductions": canonical_reductions, "final_target": records[11250]["target"],
                "final_theorem": "OMA.Green14Gap112", "assembly_sha256": digest(data),
                "w10_source": graph["w10"]["seq"], "supplemental_research_build": True}
    (output / "source-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for label in ("archive", "canonical", "graph", "request", "output"):
        parser.add_argument("--" + label, required=True, type=Path)
    args = parser.parse_args()
    assemble(args.archive, args.canonical, json.loads(args.graph.read_bytes()),
             json.loads(args.request.read_bytes()), args.output)
