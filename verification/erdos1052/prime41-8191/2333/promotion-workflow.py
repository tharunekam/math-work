"""Build the verification workflow for a single immutable fork commit."""
from pathlib import Path
import re
import sys
import yaml


def workflow(template, head, proof, windows_label):
    if not re.fullmatch(r"[0-9a-f]{40}", head) or windows_label not in ("windows-latest", "windows-2022"):
        raise ValueError("invalid revision or platform")
    if not re.fullmatch(r"proofs/Erdos1052[.A-Za-z0-9_]+\.lean",proof):
        raise ValueError("unexpected proof path")
    stock = "verification/erdos1052/prime41-8191/"
    data = template.replace("Verify the final 8191 supplier proof on the current Windows runner",
                            "Verify the one-file 8191 submission branch")
    data = data.replace(".github/workflows/erdos1052-forced8191-2022.yml",
                        ".github/workflows/erdos1052-forced8191-clean.yml")
    data = data.replace(stock+"current-stock.py", stock+"check-clean.py")
    data = data.replace("      - research/erdos1052/prime41-8191/repaired-input/*.lean",
                        "      - "+stock+"clean-input.json")
    data = data.replace("            /research/erdos1052/prime41-8191/repaired-input/",
                        "            /"+stock+"clean-input.json")
    data = data.replace("repository: lefttosolve2/open-math-agents",
                        "repository: tharunekam/open-math-agents")
    original = "          ref: 1ec8bdb716e94de3250b015354b86fe1049e0102"
    assert data.count(original)==1
    data = data.replace(original,"          ref: '"+head+"'\n          fetch-depth: 2")
    data = data.replace("            /data/\n", "            /"+proof+"\n            /data/\n")
    data = data.replace("path: result/h1/","path: result/clean/").replace("forced-8191-verdict-","forced-8191-clean-verdict-")
    data = data.replace("runs-on: windows-latest", "runs-on: "+windows_label)
    if windows_label=="windows-2022":
        data=data.replace("forced-8191-winlatest-", "forced-8191-win2022-")
    parsed=yaml.safe_load(data)["jobs"]["forced-8191"]["steps"]
    checkout=next(step["with"] for step in parsed if step.get("with",{}).get("path")=="canonical")
    assert checkout["ref"]==head and checkout["fetch-depth"]==2 and "/"+proof in checkout["sparse-checkout"]
    assert all("current-stock.py" not in str(step) for step in parsed)
    return data


if __name__=="__main__":
    template, head, proof, label, output = sys.argv[1:]
    Path(output).write_text(workflow(Path(template).read_text(),head,proof,label))
