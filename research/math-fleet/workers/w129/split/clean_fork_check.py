"""Bind the second stock check to immutable fork and canonical heads."""
import argparse
import json
from pathlib import Path
import re
import textwrap

HERE = Path(__file__).resolve().parent
MANIFEST = json.loads((HERE / "ready/manifest.json").read_text())


def build(stage, base, fork, direct_hash=None):
    if not all(re.fullmatch(r"[0-9a-f]{40}", h) for h in (base, fork)):
        raise ValueError("expected full lowercase Git commit IDs")
    parent, *children = MANIFEST["reductions"]
    if stage == "direct":
        if not direct_hash or not re.fullmatch("[0-9a-f]{64}", direct_hash):
            raise ValueError("a direct proof must have an audited SHA256")
        groups = [[{"path": "proofs/" + MANIFEST["problem"] + ".lean", "sha256": direct_hash}]]
    elif stage == "parent":
        groups = [[parent]]
    elif stage == "children":
        leaves = MANIFEST["proofs"]
        groups = [children] + [leaves[n:n+2] for n in range(0, len(leaves), 2)]
    else:
        raise ValueError("unknown submission stage")
    bounds = [[(row["path"], row["sha256"]) for row in group] for group in groups]
    paths = [path for group in bounds for path, _ in group]
    template = HERE / "sign-cases.yml"
    if not template.is_file():
        template = next(parent / ".github/workflows/w129-sign-cases.yml" for parent in HERE.parents
                        if (parent / ".github/workflows/w129-sign-cases.yml").is_file())
    source = template.read_text()
    source = source.replace("Official Lean checks for the eight H4 sign cases",
                            "Verify the clean H4 " + stage + " fork submission")
    source = source.replace("w129-sign-cases.yml","w129-clean-" + stage + ".yml")
    source = source.replace("      - 'research/math-fleet/workers/w129/split/ready/**'\n", "")
    source = source.replace("            research/math-fleet/workers/w129/split/ready\n","")
    source = source.replace("group: w129-h4-sign-cases","group: w129-h4-clean-" + stage)
    source = source.replace("        group: [0, 1, 2, 3, 4]", f"        group: {list(range(len(groups)))}")
    source = source.replace("      CANONICAL: " + MANIFEST["canonical_base"],
                            f"      CANONICAL: {base}\n      FORK_HEAD: {fork}")
    marker = "      - name: Obtain the canonical checker"
    checkout = """      - name: Read the immutable clean submission
        uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262
        with:
          repository: tharunekam/open-math-agents
          ref: ${{ env.FORK_HEAD }}
          fetch-depth: 2
          path: candidate
          persist-credentials: false
          sparse-checkout-cone-mode: false
          sparse-checkout: |
"""
    source = source.replace(marker,checkout+"".join("            /"+p+"\n" for p in paths)+marker)
    begin = source.index("          python3 - <<'PYTHON'")
    end = source.index("      - name: Restore the exact Lean",begin)
    check = """test "$(git -C candidate rev-parse HEAD)" = "$FORK_HEAD"
test "$(git -C candidate show -s --format=%P HEAD)" = "$CANONICAL"
git -C candidate diff --no-renames --name-status "$CANONICAL" HEAD > result/fork-diff.txt
printf '%s\\n' "$FORK_HEAD" > result/fork-head.txt
python3 - <<'PYTHON'
import hashlib, json, os, pathlib, shutil
root = pathlib.Path("canonical")
groups = GROUP_CONTENT
expected = {f"A\\t{p}" for group in groups for p, _ in group}
assert expected == set(pathlib.Path("result/fork-diff.txt").read_text().splitlines())
catalog = json.loads((root/"data/catalog.json").read_text())
assert catalog["meta"]["upstreamCommit"] == os.environ["FORMAL"]
PARENT_CHECK
for group in groups:
    for path, digest in group:
        src = pathlib.Path("candidate")/path
        data = src.read_bytes()
        assert 0 < len(data) <= 524288 and hashlib.sha256(data).hexdigest() == digest
        assert not (root/path).exists()
        (root/path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, root/path)
selected = groups[int(os.environ["GROUP"])]
pathlib.Path("result/selected").write_text("".join(path + "\\n" for path, _ in selected))
PYTHON
"""
    parent_check = ""
    if stage == "children":
        parent_check = (f"assert hashlib.sha256((root/{parent['path']!r}).read_bytes()).hexdigest()"
                        f" == {parent['sha256']!r}")
    check = check.replace("GROUP_CONTENT",repr(bounds)).replace("PARENT_CHECK",parent_check)
    source = source[:begin]+textwrap.indent(check,"          ")+source[end:]
    return source.replace("name: w129-sign-cases-${{ matrix.group }}",
                          "name: w129-clean-"+stage+"-${{ matrix.group }}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage",choices=["direct","parent","children"])
    parser.add_argument("base")
    parser.add_argument("fork")
    parser.add_argument("--direct-sha256")
    args = parser.parse_args()
    print(build(args.stage,args.base,args.fork,args.direct_sha256), end="")
