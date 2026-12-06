"""Check all expanded prefix domains using cached ordinary-kernel geometric sums."""
from concurrent.futures import ThreadPoolExecutor
import base64
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
ORIGINAL = "40368458a6a96300334d935f056e3008616655f3"
ARTIFACT = 15959396441
ARCHIVE_SHA256 = "874a313890d83ee35522a4516c2dc07ff6934318324a78a2693ac8d300dc4bcb"
NAMESPACE = "Erdos142Interval90.AdjacentHalves."
sys.path.insert(0, str(HERE.parent / "halves"))
sys.path.insert(0, str(HERE.parent / "unit"))
from assemble import balanced, render as assemble
from packed import atoms, code
from render import geometry
from replay_duals import verify


def digest(data):
    return hashlib.sha256(data).hexdigest()


def load_original(build):
    command = [
        "gh", "api",
        f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{ARTIFACT}/zip",
    ]
    archive = subprocess.check_output(command)
    assert digest(archive) == ARCHIVE_SHA256
    (build / "original-compressed21.zip").write_bytes(archive)
    with zipfile.ZipFile(io.BytesIO(archive)) as zipped:
        receipt = json.loads(zipped.read("build/compressed21-kernel.json"))
        assert receipt["worker"] == ORIGINAL and receipt["exit_status"] == 0
        assert receipt["numeric"]["profiles"] == 1011
        for name, expected in receipt["sources"].items():
            path = PurePosixPath(name)
            assert len(path.parts) == 1 and path.suffix == ".lean"
            content = zipped.read("build/" + name)
            assert digest(content) == expected, name
            (build / name).write_bytes(content)
    # Preserve the original ZIP bytes for durable upstream source custody.
    encoded = base64.b64encode(archive).decode("ascii")
    print("BEGIN_VERIFIED_COMPRESSED21_ZIP", flush=True)
    for first in range(0, len(encoded), 12000):
        print(encoded[first:first+12000], flush=True)
    print("END_VERIFIED_COMPRESSED21_ZIP", flush=True)
    return receipt


def render_group(indices, records, memberships, rows, identifiers, pages, build, name):
    lines = ["import PackedForest"] + ["import " + page for page in pages]
    lines += [
        "", "namespace " + NAMESPACE + name,
        "open FourTermInterval FourTermInterval.AffineCover",
        "open FourTermInterval.AffineCover.DigitCover",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 65536", "",
    ]
    words = []
    families = []
    for index in indices:
        leaves = []

        def render_tree(tree):
            if tree[0] == "s":
                left = render_tree(tree[2])
                right = render_tree(tree[3])
                return f"(.split {45+tree[1]} {left} {right})"
            weighted = [(row, 1) for row in tree[2]] if tree[0] == "l" else tree[2]
            coefficient = sum(code(rows[row][:4]) * weight for row, weight in weighted)
            charge = sum(rows[row][3] * weight for row, weight in weighted)
            row_terms = ", ".join(
                f"(Atoms.{identifiers[tuple(rows[row][:4])]}, {weight})"
                for row, weight in weighted
            )
            label = f"dual{index:04}_{len(leaves):03}"
            lines.extend([
                f"def {label} : PackedForest.Dual :=",
                f"  ⟨{tree[1]}, {coefficient}, {charge}, [{row_terms}], by decide +kernel⟩",
                "",
            ])
            leaves.append(label)
            return f"(.leaf {label})"

        expression = render_tree(records[index][1])
        values = memberships[index]
        assert values
        lines += [
            f"def tree{index:04} : PackedForest.Tree := {expression}",
            f"def words{index:04} : List Nat := {values}",
            f"theorem family{index:04} : Family words{index:04} :=",
            f"  PackedForest.family (tree := tree{index:04}) (by decide +kernel)",
            "",
        ]
        words.append(f"words{index:04}")
        families.append(f"family{index:04}")
    lines += [
        "def words : List Nat := " + balanced(words, "append"),
        "theorem family : Family words := " + balanced(families, "union"),
        "#print axioms family",
        "end " + NAMESPACE + name, "",
    ]
    (build / (name + ".lean")).write_text("\n".join(lines), encoding="utf-8", newline="\n")


def main():
    build = Path(sys.argv[1]).resolve()
    executable = Path(sys.argv[2]).resolve()
    build.mkdir(parents=True, exist_ok=True)
    spec = importlib.util.spec_from_file_location("stock_checker", HERE.parent / "extrema" / "check.py")
    stock = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(stock)
    version = subprocess.check_output([str(executable), "--version"], text=True).strip()
    assert "4.33.1" in version and stock.COMPILER in version

    def native_process(working, log, *arguments):
        command = [str(executable), *arguments]
        log.with_suffix(".command").write_text(json.dumps(command) + "\n", encoding="utf-8")
        with log.open("w", encoding="utf-8", newline="\n") as stream:
            result = subprocess.run(
                command, cwd=working, env=os.environ | {"LEAN_PATH": str(working)},
                stdout=stream, stderr=subprocess.STDOUT, timeout=7200,
            )
        output = log.read_text(encoding="utf-8")
        if result.returncode or re.search(r"(?m)\b(?:warning|error):", output):
            raise RuntimeError(f"{log.stem}: exit {result.returncode}\n{output[-6000:]}")

    stock.checked_process = native_process
    original = load_original(build)
    receipt = json.loads((HERE / "dual-domains-receipt.json").read_bytes())
    data = (HERE / "compressed21.jsonl").read_bytes()
    assert digest(data) == receipt["compressed_sha256"] == original["compressed_source"]
    records = [json.loads(line) for line in data.splitlines()]
    assignment = (HERE / "dual-domains-assignment.txt").read_bytes()
    assert digest(assignment) == receipt["assignment_sha256"]
    pairs = [tuple(map(int, line.split())) for line in assignment.splitlines()]
    masks = [mask for mask, _ in pairs]
    assert len(masks) == len(set(masks)) == receipt["profiles"] == 10015
    assert masks == sorted(masks)
    memberships = [[] for _ in records]
    for mask, index in pairs:
        assert 0 <= index < len(records)
        memberships[index].append(mask)
    numeric = verify([[mask, records[index][1]] for mask, index in pairs])
    expected = receipt["independent_physical_replay"]
    for key in ("profiles", "nodes", "leaves"):
        assert numeric[key] == expected[key]
    assert numeric["weighted_rows"] == expected["weightedRows"]
    assert numeric["denominators"] == {int(k): v for k, v in expected["denominators"].items()}
    (build / "independent-domain-replay.json").write_text(json.dumps(numeric, indent=2) + "\n")

    checked = set()

    def compile_module(module):
        stock.kernel(build, module)
        print(json.dumps({"checked": module, "exit_status": 0}), flush=True)

    def restore(module):
        if module == "Std" or module in checked:
            return
        for dependency in stock.imports(build / (module + ".lean")):
            restore(dependency)
        compile_module(module)
        checked.add(module)

    shutil.copyfile(HERE / "PackedForest.lean", build / "PackedForest.lean")
    restore("PackedForest")
    restore("AdjacentBank")
    helper_axioms = stock.audit(build, "AuditPackedForest", [
        ("PackedForest", NAMESPACE + "PackedForest." + name)
        for name in ("Dual.sound", "sound", "family")
    ])

    helper_result = {
        "worker": os.environ["GITHUB_SHA"],
        "compiler": version,
        "original_zip_sha256": ARCHIVE_SHA256,
        "axioms": helper_axioms,
        "exit_status": 0,
        "scope": "Soundness of cached geometric duals and their finite split families.",
        "sources": {
            path.name: digest(path.read_bytes())
            for path in sorted(build.glob("*.lean"))
        },
    }
    (build / "packed-forest-core.json").write_text(json.dumps(helper_result, indent=2) + "\n", encoding="utf-8")
    if sys.argv[3:] == ["--helper-only"]:
        print(json.dumps({key: value for key, value in helper_result.items() if key != "sources"}, indent=2), flush=True)
        return

    rows = geometry()

    def keys(tree):
        if tree[0] == "s":
            return keys(tree[2]) | keys(tree[3])
        weighted = [(row, 1) for row in tree[2]] if tree[0] == "l" else tree[2]
        return {tuple(rows[row][:4]) for row, _ in weighted}

    used = set().union(*(keys(tree) for _, tree in records))
    identifiers, pages = atoms(used, build, "Compressed21")
    for page in pages:
        path = build / (page + ".lean")
        path.write_bytes(path.read_bytes().replace(b"\r\n", b"\n"))
        assert digest(path.read_bytes()) == original["sources"][path.name]
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(compile_module, pages))

    groups = []
    ordered = []
    for first in range(0, len(records), 16):
        indices = list(range(first, min(first+16, len(records))))
        module = f"DualDomain21Group{first//16:03}"
        render_group(indices, records, memberships, rows, identifiers, pages, build, module)
        groups.append(module)
        for index in indices:
            ordered.extend(memberships[index])
    assert sorted(ordered) == masks
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(compile_module, groups))
    root = "DualDomain21Catalogue"
    assemble(groups, build, root, ordered)
    path = build / (root + ".lean")
    path.write_bytes(path.read_bytes().replace(b"\r\n", b"\n"))
    compile_module(root)
    final_axioms = stock.audit(build, "AuditDualDomains21", [
        ("AdjacentBank", NAMESPACE + "bounds_sound"),
        (root, NAMESPACE + root + ".aligned"),
        (root, NAMESPACE + root + ".upper"),
    ])
    result = {
        "worker": os.environ["GITHUB_SHA"],
        "compiler": version,
        "original_source": ORIGINAL,
        "original_zip_sha256": ARCHIVE_SHA256,
        "assignment_sha256": receipt["assignment_sha256"],
        "numeric": numeric,
        "templates": len(records),
        "atom_pages": len(pages),
        "groups": len(groups),
        "helper_axioms": helper_axioms,
        "final_axioms": final_axioms,
        "exit_status": 0,
        "scope": "The complete listed 10015-prefix family has total count at most 40.",
        "complete_population_21": False,
        "sources": {
            path.name: digest(path.read_bytes())
            for path in sorted(build.glob("*.lean"))
        },
    }
    (build / "dual-domains-kernel.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: value for key, value in result.items() if key != "sources"}, indent=2), flush=True)


if __name__ == "__main__":
    main()
