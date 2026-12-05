"""Materialize and independently replay the recorded 45-position dual certificate."""
import hashlib
import json
from pathlib import Path
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from replay import replay
from shard import emit

ARCHIVE_SHA256 = "b2cbff254e833d1f6d186369e1c3ef5c989f6e2761189a5ae92c5d2c726322ed"
NAME = "AdaptiveSharp45"
LEAF_LIMIT = 5
BATCH_SIZE = 6


def make_join(tree, modules):
    definitions = []
    next_terminal = 0

    def walk(node, yes, no):
        nonlocal next_terminal
        if node[0] != "s":
            leaves = 1
        else:
            leaves = count_leaves(node)
        if leaves <= LEAF_LIMIT:
            answer = f"check{next_terminal}"
            next_terminal += 1
            return answer, 1
        i = node[1]
        chosen, first = walk(node[2], [i, *yes], no)
        omitted, second = walk(node[3], yes, [i, *no])
        proof = f"(branch_split {i} {chosen} {omitted})"
        if first + second < 18:
            return proof, first + second
        name = f"branch{len(definitions)}"
        definitions.append(
            f"private theorem {name} : ConditionalBranch bankWith32 45 24 {yes} {no} :=\n  {proof}"
        )
        return name, 1

    def count_leaves(node):
        if node[0] != "s":
            return 1
        return count_leaves(node[2]) + count_leaves(node[3])

    root, _ = walk(tree, [], [])
    prelude = [
        "\n".join("import " + m for m in modules),
        f"namespace FourTermInterval.AffineCover.{NAME}",
        "set_option maxHeartbeats 0\nset_option maxRecDepth 32768",
    ]
    closing = [
        f"theorem joined : ConditionalBranch bankWith32 45 24 [] [] :=\n  {root}",
        "theorem upperAfter32 (h32 : ∀ s : Nat → Bool, Free s 32 → count s 0 32 ≤ 18)\n"
        "    {s : Nat → Bool} (free : Free s 45) : count s 0 45 ≤ 24 :=\n"
        "  joined (bankWith32_sound h32) s free (by simp) (by simp)",
        "#print axioms upperAfter32",
        f"end FourTermInterval.AffineCover.{NAME}",
    ]
    return "\n\n".join(prelude + definitions + closing) + "\n", next_terminal


def prepare(destination):
    archive = ROOT / "integer-duals.zip"
    if hashlib.sha256(archive.read_bytes()).hexdigest() != ARCHIVE_SHA256:
        raise ValueError("The archived integer dual has an unexpected digest")
    filename = "warm-45-24-verified32.json"
    with zipfile.ZipFile(archive) as z:
        receipt = json.loads(z.read("benchmarks.json"))
        data = z.read(filename)
    record = next(row for row in receipt["results"] if row["file"] == filename)
    if hashlib.sha256(data).hexdigest() != record["sha256"]:
        raise ValueError("The extracted width-45 tree differs from the benchmark manifest")
    tree = json.loads(data)
    stats = replay(tree, 45, 24, "verified32")
    if stats != {"splits":5333, "leaves":5334, "priced_rows":133920}:
        raise ValueError(f"Width-45 tree statistics changed: {stats}")

    destination.mkdir(parents=True, exist_ok=True)
    terminal_count, part_count = emit(
        destination, 45, 24, "verified32", tree, NAME,
        leaf_size=LEAF_LIMIT, batch_size=BATCH_SIZE,
    )
    modules = [f"{NAME}Part{i:03}" for i in range(part_count)]
    join, counted = make_join(tree, modules)
    assert counted == terminal_count
    (destination / f"{NAME}.lean").write_text(join)
    manifest = {
        "module": NAME, "parts": modules, "terminal_subtrees": terminal_count,
        "tree_sha256": record["sha256"], "archive_sha256": ARCHIVE_SHA256,
        "integer_replay": stats, "generated_sha256": {
            p.name: hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(destination.glob(f"{NAME}*.lean"))
        },
    }
    (destination / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"Integer replay passed: {stats['leaves']} leaves, {terminal_count} terminal subtrees, {part_count} independent Lean modules",flush=True)
    return manifest

if __name__ == "__main__":
    prepare(Path(sys.argv[1]).resolve())
