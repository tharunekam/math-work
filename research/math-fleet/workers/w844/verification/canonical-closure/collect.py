"""Compute positive proof closure from every physically landed member of the selected families."""
import base64
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import urllib.request

ROOTS = (
    "OeisA247824.conjecture_2", "mo-341854", "mo-387302", "mo-489584",
    "oeis-a117547", "Erdos239.erdos_239.R1.H2",
)
PIN = "a64cd0de2f18cf555dc55bc5ba22ea39dbe7811b"
BRANCH = "research/math-fleet/w844"
ARCHIVE = "research/math-fleet/workers/w844/verification/canonical-closure"
HYPOTHESES = re.compile(
    r"^def\s+H([1-9])\s*:\s*Prop\s*:=\s*(.*?)(?=^\s*(?:def|theorem|lemma|end|namespace|open|section|variable|@\[)\b|\Z)", re.S | re.M)

def git(cwd, *args):
    return subprocess.check_output(["git", "-C", str(cwd), *args])

def source_code(text):
    """Remove line and nested block comments using the same boundaries as the canonical linter."""
    out = []
    index = depth = 0
    while index < len(text):
        if not depth and text.startswith("--", index):
            end = text.find("\n", index)
            index = len(text) if end < 0 else end
        elif text.startswith("/-", index):
            depth += 1
            index += 2
        elif depth and text.startswith("-/", index):
            depth -= 1
            index += 2
        else:
            if not depth:
                out.append(text[index])
            index += 1
    assert not depth
    return "".join(out)

def source_entry(entry, commit):
    path, oid = entry
    url = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{commit}/{path}"
    last_error = None
    for _ in range(3):
        try:
            with urllib.request.urlopen(url, timeout=35) as response:
                data = response.read()
            if hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() != oid:
                raise ValueError("Source differs from pinned Git blob")
            break
        except Exception as error:
            last_error = error
    else:
        raise RuntimeError(f"{path}: {last_error}")
    code = source_code(data.decode("utf-8-sig"))
    name = path.partition("/")[2][:-5]
    if path.startswith("proofs/"):
        markers = re.findall(r"\btheorem\s+OMA\.(solution|disproof)\s*:", code)
        return path, {"id": name, "blob": oid, "polarity": markers[0] if len(markers) == 1 else "unknown",
                      "declarations": markers}
    hypotheses = {int(i): text for i, text in HYPOTHESES.findall(code)}
    target = re.fullmatch(r"(.+)\.R\d{1,2}", name).group(1)
    if not 2 <= len(hypotheses) <= 4 or list(sorted(hypotheses)) != list(range(1, len(hypotheses) + 1)):
        raise ValueError(f"Unrecognized canonical reduction {path}")
    main = re.search(r"\btheorem\s+main\s*:\s*(.*?)\s*:=", code, re.S)
    if main is None:
        raise ValueError(f"Missing canonical reduction theorem: {path}")
    return path, {"id": name, "target": target, "blob": oid, "hypotheses": hypotheses, "conclusion": main.group(1)}

def report(commit, repo):
    matched = {}
    sizes = {}
    for folder in ("proofs", "reductions"):
        rows = git(repo, "ls-tree", "-r", "--full-tree", commit, "--", folder).decode().splitlines()
        sizes[folder] = len(rows)
        for row in rows:
            meta, path = row.split("\t")
            target = path.partition("/")[2].removesuffix(".lean")
            if any(target == prefix or target.startswith(prefix + ".") for prefix in ROOTS):
                matched[path] = meta.split()[2]
    with concurrent.futures.ThreadPoolExecutor(10) as jobs:
        records = dict(jobs.map(lambda item: source_entry(item, commit), sorted(matched.items())))
    proven, refuted, alternatives = {}, {}, {}
    unresolved = []
    for path, item in records.items():
        if path.startswith("proofs/"):
            if item["polarity"] == "solution":
                proven[item["id"]] = path
            elif item["polarity"] == "disproof":
                refuted[item["id"]] = path
            else:
                unresolved.append(path)
        else:
            alternatives.setdefault(item["target"], []).append(path)
    progress = True
    while progress:
        progress = False
        for target, reductions in alternatives.items():
            for path in reductions:
                item = records[path]
                children = [item["id"] + ".H" + str(i) for i in item["hypotheses"]]
                if all(child in proven for child in children) and target not in proven:
                    proven[target] = {"reduction": path, "positive_children": children}
                    progress = True
    return {"canonical": commit, "physical_counts": sizes, "prefixes": list(ROOTS), "physical_entries": records,
            "positive_closure": proven, "direct_disproofs": refuted, "unrecognized_proofs": unresolved,
            "alternatives": {k: {p: [records[p]["id"] + ".H" + str(i) for i in records[p]["hypotheses"]
                                     if records[p]["id"] + ".H" + str(i) not in proven]
                                 for p in v} for k, v in alternatives.items()},
            "negative_control": "A refutation never supplies a positive child to a reduction.",
            "controls": {key: proven.get(key) for key in ("oeis-a117547", "Erdos239.erdos_239.R1.H2")}}

def main():
    with tempfile.TemporaryDirectory() as d:
        repo = Path(d) / "canonical.git"
        subprocess.run(["git", "init", "--bare", "-q", str(repo)], check=True)
        git(repo, "remote", "add", "origin", "https://github.com/lefttosolve2/open-math-agents.git")
        git(repo, "fetch", "-q", "--depth=1", "--filter=blob:none", "origin", "main")
        current = git(repo, "rev-parse", "FETCH_HEAD").decode().strip()
        refs = list(dict.fromkeys([PIN, current]))
        for commit in refs:
            if commit != current:
                git(repo, "fetch", "-q", "--depth=1", "--filter=blob:none", "origin", commit)
            data = report(commit, repo)
            if any(value is None for value in data["controls"].values()):
                raise ValueError("Known closed controls failed")
            name = f"canonical-{commit[:12]}.json"
            raw = (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode()
            dest = Path(os.environ["RUNNER_TEMP"]) / name
            dest.write_bytes(raw)
            upload = {"branch": BRANCH, "message": f"W844 archive physical canonical proof closure at {commit[:12]}",
                      "content": base64.b64encode(raw).decode()}
            result = subprocess.run(["gh", "api", "--method", "PUT",
                f"repos/tharunekam/math-work/contents/{ARCHIVE}/{name}", "--input", "-"],
                input=json.dumps(upload).encode(), capture_output=True)
            if result.returncode:
                existing = subprocess.check_output(["gh", "api",
                    f"repos/tharunekam/math-work/contents/{ARCHIVE}/{name}?ref={BRANCH}", "--jq", ".sha"]).decode().strip()
                expected = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
                if existing != expected:
                    raise RuntimeError(result.stderr.decode())
            print(commit, data["physical_counts"], len(data["physical_entries"]), data["controls"], flush=True)

if __name__ == "__main__":
    main()
