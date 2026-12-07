"""Check that the fork adds exactly the two remaining admitted inputs to its canonical parent."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


def main():
    source = Path(__file__).with_name("inputs.json")
    spec = json.loads(source.read_bytes())
    work = Path.cwd() / "canonical"
    output = Path.cwd() / "result"

    def git(*args):
        return subprocess.check_output(["git", "-C", str(work), *args], text=True).strip()

    if ([git("rev-parse", ref) for ref in ("HEAD", "HEAD^", "HEAD^{tree}")] !=
            [spec["head"], spec["base"], spec["tree"]] or git("status", "--porcelain")):
        raise ValueError("incorrect or dirty fork checkout")
    expected = {row["path"] for row in spec["files"].values()}
    if sorted(git("diff", "--name-status", spec["base"], spec["head"]).splitlines()) != sorted(
            "A\t" + path for path in expected):
        raise ValueError("the fork diff includes other changes")
    for path, expected_blob in spec["canonical_inputs"].items():
        if git("rev-parse", "HEAD:" + path) != expected_blob:
            raise ValueError("canonical prerequisite or checker changed at " + path)
    actual = {}
    for name, row in spec["files"].items():
        path = row["path"]
        data = (work / path).read_bytes()
        if (len(data) != row["bytes"] or sha256(data).hexdigest() != row["sha256"]
                or git("rev-parse", "HEAD:" + path) != row["git_blob"]):
            raise ValueError("source changed at " + path)
        args = [sys.executable, "-X", "utf8", "-I", "tools/lint.py", path, "data/catalog.json"]
        lint = subprocess.run(args, cwd=work, capture_output=True)
        (output / (name + "-lint.json")).write_bytes(lint.stdout)
        (output / (name + "-lint.stderr")).write_bytes(lint.stderr)
        report = json.loads(lint.stdout)
        if lint.returncode or lint.stderr or not report["ok"] or report["errors"]:
            raise ValueError("canonical lint failed at " + path)
        actual[name] = {**row, "lint": report}
    receipt = {"base": spec["base"], "commit": spec["head"], "tree": spec["tree"], "files": actual}
    (output / "clean-tree.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"base": spec["base"], "head": spec["head"], "tree": spec["tree"],
                      "files_verified": len(actual)}))


if __name__ == "__main__":
    main()
