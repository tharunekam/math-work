"""Authenticate the clean E1191 fork and compare every checker input with canonical main."""
import hashlib
import json
from pathlib import Path
import subprocess

OLD = "8afef55b0ace2769886d542934cc06bd4feaa49a"
BASE = "755ff3f025a719213e19e8e4b0c920e986f2f7bb"
HEAD = "a67c39dfbb1c1c106afd0db17b4436b79155c866"
TREE = "66edfd1482bcf6915c7949b3ce17698ec59c22ef"
MAIN = "8efada26c95746a7b8000cf1a1aaf6d04a1c5a26"
ID = "Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1"
FILES = {
    "reductions/" + ID + ".lean": (
        "29828f3ec6d5b1f61ec23e292d7789cc0b8d5a7f", "ff371c011501904ee8c92efa96714c3bbf061ff84ac401d5a74716f8f02170a7"),
    "proofs/" + ID + ".H1.lean": (
        "cdee8a947b5807285b0800bb85ff051c98c31737", "c19239dad954f005c0fcd7de814af62475f8909b0801e26a06ddc6978526e193"),
}
DEPENDENCIES = ["tools", "data/catalog.json", "reductions/Erdos1191.erdos_1191.parts.i.R2.lean",
                "reductions/Erdos1191.erdos_1191.parts.i.R2.H1.R3.lean"]


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()


def oid(repo, path):
    return git(repo, "rev-parse", "HEAD:" + path)


def main():
    assert git("canonical", "rev-parse", "HEAD") == HEAD
    assert git("canonical", "rev-parse", "HEAD^{tree}") == TREE
    assert git("canonical", "rev-parse", "HEAD^") == OLD
    assert git("canonical", "rev-parse", "HEAD^^") == BASE
    assert git("latest", "rev-parse", "HEAD") == MAIN
    assert not git("canonical", "status", "--porcelain")
    assert not git("latest", "status", "--porcelain")
    delta = git("canonical", "diff", "--name-status", BASE, HEAD).splitlines()
    assert sorted(delta) == sorted("A\t" + p for p in FILES), delta
    payload = {}
    for p, (blob, digest) in FILES.items():
        data = (Path("canonical") / p).read_bytes()
        assert git("canonical", "hash-object", p) == oid("canonical", p) == blob
        assert hashlib.sha256(data).hexdigest() == digest
        payload[p] = {"blob": blob, "sha256": digest, "bytes": len(data)}
    deps = {p: [oid("canonical", p), oid("latest", p)] for p in DEPENDENCIES}
    expected_formal = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    for repo in ("canonical", "latest"):
        assert json.loads((Path(repo)/"data/catalog.json").read_bytes())["meta"]["upstreamCommit"] == expected_formal
    out = Path("results")
    out.mkdir(exist_ok=True)
    (out/"paths.txt").write_text("".join(p+"\n" for p in FILES))
    (out/"clean-fork.json").write_text(json.dumps({"original_pr":226118,"head":HEAD,"tree":TREE,
        "inherited_parent":OLD,"fork_base":BASE,"current_upstream":MAIN,"delta":delta,
        "sources":payload,"checker_and_prerequisite_trees":deps,
        "same_checker_and_prerequisites":all(a==b for a,b in deps.values())}, indent=2)+"\n")


if __name__ == "__main__":
    main()
