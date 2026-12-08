"""Check the tracked clean-fork files and restore the existing native checker environment."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
loader = runpy.run_path(str(HERE.parent / "checker-windows/prepare.py"))
git = loader["git"]
result = loader["RESULT"]
repo = loader["CANONICAL"]
parent, proof = loader["PARENT"], loader["PROOF"]


def verify_tree(pins):
    base, head = pins["base"], pins["head"]
    assert git(repo, "rev-parse", "HEAD") == head
    assert git(repo, "rev-parse", "HEAD^{tree}") == pins["tree"]
    assert not git(repo, "status", "--porcelain")
    parents = git(repo, "rev-list", "-1", "--parents", "HEAD").split()[1:]
    old = "8afef55b0ace2769886d542934cc06bd4feaa49a"
    parent_blob = "29828f3ec6d5b1f61ec23e292d7789cc0b8d5a7f"
    if pins["mode"] == "extend_existing_pr":
        assert len(parents) == 2 and set(parents) == {old, base}, parents
        added = [parent, proof]
    elif pins["mode"] == "parent_on_main":
        assert parents == [base], parents
        assert git(repo, "rev-parse", base + ":" + parent) == parent_blob
        added = [proof]
    else:
        raise ValueError("Unknown clean submission mode")
    delta = git(repo, "diff", "--name-status", base, head).splitlines()
    assert set(delta) == {"A\t" + p for p in added}, delta
    assert json.loads((repo / "data/catalog.json").read_bytes())["meta"]["upstreamCommit"] == loader["FC"]
    material = {}
    for path, expected in [(parent, parent_blob), (proof, pins["proof_blob"])]:
        assert git(repo, "hash-object", path) == git(repo, "rev-parse", "HEAD:" + path) == expected
        raw = (repo / path).read_bytes()
        (result / Path(path).name).write_bytes(raw)
        material[path] = {"blob": expected, "sha256": sha256(raw).hexdigest(), "bytes": len(raw)}
    worker_source = pins.get("worker_source", proof)
    assert worker_source in (proof, "verification/warning-free/" + proof)
    assert (repo / proof).read_bytes() == (loader["HARNESS"] / loader["WORKER"] / worker_source).read_bytes()
    loader["save"]("clean-tree.json", dict(pins, worker_commit=os.environ["GITHUB_SHA"],
                                         files=material, delta=delta, parents=parents))


if __name__ == "__main__":
    result.mkdir(exist_ok=True)
    verify_tree(json.loads((HERE / "inputs.json").read_bytes()))
    loader["prepare_formal"]()
