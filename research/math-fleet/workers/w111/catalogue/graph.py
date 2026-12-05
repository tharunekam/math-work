"""Extract canonical proof outcomes and exact reduction hypotheses from a pinned upstream archive."""
import argparse
import gzip
import hashlib
import json
import os
import re
import subprocess
import tarfile
from pathlib import Path

REPO = "https://codeload.github.com/lefttosolve2/open-math-agents/tar.gz/"
HYP = re.compile(r"^def\s+H([1-4])\s*:\s*Prop\s*:=", re.M)
OUTCOME = re.compile(r"\b(?:theorem|lemma)\s+OMA\.(solution|disproof)\s*:")


def read_archive(sha):
    records = {}
    counts = {"reductions": 0, "proofs": 0, "statements": 0}
    with subprocess.Popen(["curl", "--fail", "--location", "--silent", "--show-error",
                           "--connect-timeout", "30", "--max-time", "1400", REPO + sha],
                          stdout=subprocess.PIPE) as fetch:
        with tarfile.open(fileobj=fetch.stdout, mode="r|gz") as archive:
            for entry in archive:
                parts = entry.name.split("/")
                if len(parts) != 3 or parts[1] not in counts or not entry.isfile() or not parts[2].endswith(".lean"):
                    continue
                folder, target = parts[1], parts[2][:-5]
                if folder == "reductions":
                    source = archive.extractfile(entry).read().decode()
                    numeric = sorted(set(HYP.findall(source)))
                    if not numeric:
                        raise ValueError("missing reduction hypotheses: " + target)
                    value = "".join(numeric)
                elif folder == "proofs":
                    source = archive.extractfile(entry).read().decode()
                    # Prefer an undecided polarity over guessing on nonstandard historical sources.
                    without_comments = re.sub(r"/\-[\s\S]*?\-/|--[^\n]*", "", source)
                    forms = set(OUTCOME.findall(without_comments))
                    value = forms.pop() if len(forms) == 1 else "present"
                else:
                    value = "statement"
                key = (target, folder)
                if key in records:
                    raise ValueError("duplicate canonical file: " + target)
                records[key] = value
                counts[folder] += 1
        # Consume gzip padding before waiting for curl.
        while fetch.stdout.read(65536):
            pass
        if fetch.wait():
            raise RuntimeError("incomplete canonical archive")
    return records, counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sha")
    parser.add_argument("--out", type=Path, default=Path("."))
    args = parser.parse_args()
    if not re.fullmatch(r"[a-f0-9]{40}", args.sha):
        parser.error("expected immutable Git SHA")
    data, counts = read_archive(args.sha)
    if not all(counts.values()):
        raise ValueError("missing required archive directory")
    raw = "".join(f"{target}\t{folder}\t{value}\n" for (target, folder), value in sorted(data.items())).encode()
    args.out.mkdir(parents=True, exist_ok=True)
    target = args.out / "graph.tsv.gz"
    temp = target.with_suffix(".tmp")
    temp.write_bytes(gzip.compress(raw, mtime=0))
    os.replace(temp, target)
    print(json.dumps({"upstream": args.sha, "raw_sha256": hashlib.sha256(raw).hexdigest(),
                      "bytes": len(raw), "counts": counts}, indent=2))


if __name__ == "__main__":
    main()
