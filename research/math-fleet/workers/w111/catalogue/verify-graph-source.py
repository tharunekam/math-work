"""Cross-check every frozen graph row against its Git blob and syntactically active Lean declarations."""
import argparse
import collections
import gzip
import hashlib
import json
import re
import subprocess
import tarfile
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("repository", type=Path, help="local upstream clone containing the snapshot tree")
parser.add_argument("--snapshot", type=Path, default=Path(__file__).resolve().parent)
args = parser.parse_args()
meta = json.loads((args.snapshot / "graph-meta.json").read_text())
sha = meta["upstream"]
records = {}
with gzip.open(args.snapshot / "graph.tsv.gz", "rt") as source:
    for line in source:
        key, folder, outcome = line.rstrip("\n").split("\t")
        records[f"{folder}/{key}.lean"] = outcome
tree = subprocess.check_output(["git", "-C", str(args.repository), "ls-tree", "-r", sha, "--", "proofs", "statements", "reductions"], text=True)
blobs = {path: record.split()[2] for line in tree.splitlines() for record, path in [line.split("\t",1)] if path.endswith(".lean") and path.count("/") == 1}
assert records.keys() == blobs.keys(), "Graph paths differ from pinned Git tree"
tokens = re.compile(r'/-|--[^\n]*|"(?:[^"\\]|\\.)*"')
delimiters = re.compile(r'/-|-/')
def code(source):
    pieces = []
    at = 0
    while found := tokens.search(source, at):
        pieces.append(source[at:found.start()])
        at = found.end()
        if found.group() == "/-":
            depth = 1
            while depth:
                delim = delimiters.search(source, at)
                assert delim is not None, "Unclosed comment"
                depth += 1 if delim.group() == "/-" else -1
                at = delim.end()
        pieces.append(" ")
    pieces.append(source[at:])
    return "".join(pieces)
decl = re.compile(r"\b(?:theorem|lemma)\s+OMA\.(solution|disproof)\b")
hyp = re.compile(r"^\s*(?:def|abbrev)\s+H(\d+)\s*:\s*Prop\s*:=",re.M)
counts = collections.Counter()
differences = []
verified = set()
url = "https://codeload.github.com/lefttosolve2/open-math-agents/tar.gz/" + sha
with subprocess.Popen(["curl","--fail","--location","--silent","--show-error","--max-time","1400",url], stdout=subprocess.PIPE) as download:
    with tarfile.open(fileobj=download.stdout, mode="r|gz") as archive:
        for entry in archive:
            folderpath = entry.name.partition("/")[2]
            if folderpath not in blobs:
                continue
            raw = archive.extractfile(entry).read()
            assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == blobs[folderpath], folderpath
            assert folderpath not in verified
            verified.add(folderpath)
            folder = folderpath.split("/",1)[0]
            counts[folder] += 1
            if folder == "statements":
                value = "statement"
            else:
                lean = code(raw.decode())
                if folder == "proofs":
                    polarities = set(decl.findall(lean))
                    value = next(iter(polarities)) if len(polarities) == 1 else "present"
                else:
                    numbers = sorted({int(x) for x in hyp.findall(lean)})
                    value = "".join(str(n) for n in numbers)
            if value != records[folderpath]:
                differences.append([folderpath, records[folderpath], value])
    while download.stdout.read(65536):
        pass
    assert download.wait() == 0
assert verified == blobs.keys()
print(json.dumps(dict(upstream=sha, verified_git_blobs=len(verified), counts=counts, declaration_differences=differences), indent=2))
if differences:
    raise SystemExit(1)
