"""Find current fleet PR heads in official pre-existing checker and merger records."""
import csv
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import zipfile


def main():
    root = Path(__file__).resolve().parent
    spec = json.loads((root / "official-census-input.json").read_text())
    repo = spec["repo"]
    ids = spec["ordinary_numbers"]
    patterns = [f"refs/pull/{n}/head" for n in ids]
    raw = subprocess.check_output(["git", "-c", "protocol.version=2", "ls-remote", "--refs",
                                   f"https://github.com/{repo}.git", *patterns], text=True)
    heads = {int(ref.split("/")[2]): sha for sha, ref in csv.reader(raw.splitlines(), delimiter="\t")}
    if set(heads) != set(ids):
        raise ValueError("Incomplete official PR reference census")
    for row in spec["selected"]:
        if heads[row["id"]] != row["head"]:
            raise ValueError("A submitted head changed before this read")
    receipts = []
    for a in spec["archives"]:
        aid = a["id"]
        meta = json.loads(subprocess.check_output(["gh", "api", f"repos/{repo}/actions/artifacts/{aid}"]))
        if (meta["name"], meta["workflow_run"]["id"], meta["digest"]) != (a["n"], a["run"], a["d"]):
            raise ValueError("Official artifact provenance changed")
        blob = subprocess.check_output(["gh", "api", f"repos/{repo}/actions/artifacts/{aid}/zip"])
        if hashlib.sha256(blob).hexdigest() != a["d"].removeprefix("sha256:"):
            raise ValueError("Immutable checker archive digest mismatch")
        with zipfile.ZipFile(io.BytesIO(blob)) as archive:
            paths = [f for f in archive.namelist() if f.endswith((".tsv", ".jsonl", ".json"))]
            log = {}
            for path in paths:
                info = archive.getinfo(path)
                if info.file_size > 120000000:
                    raise ValueError("Unexpectedly large single text record")
                matches = []
                with archive.open(info) as stream:
                    for line in stream:
                        text = line.decode("utf-8", errors="replace").strip()
                        if not text:
                            continue
                        if path.endswith(".jsonl"):
                            value = json.loads(text)
                            number = value.get("pr", value.get("number"))
                            try:
                                number = int(number)
                            except (TypeError, ValueError):
                                continue
                            if number in heads:
                                matches.append({"pr": number, "exact_head_in_record": heads[number] in text,
                                                "record": value})
                            continue
                        fields = text.replace(",", "\t").split()
                        if fields and fields[0].isdigit():
                            number = int(fields[0])
                            if number in heads:
                                matches.append({"pr": number, "exact_head_in_record": heads[number] in text,
                                                "record": text})
                if matches:
                    log[path] = matches
            receipts.append({"id": aid, "official_run": a["run"], "digest": a["d"],
                             "examined_text_files": paths, "match": log})
    output = {"repo": repo, "verified_head_refs": heads, "archives": receipts}
    dest = Path(sys.argv[1])
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "official-matches.json").write_text(json.dumps(output, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    for record in receipts:
        for path, rows in record["match"].items():
            for row in rows:
                print("OFFICIAL_FLEET_PR", record["id"], path, json.dumps(row, ensure_ascii=False), flush=True)


if __name__ == "__main__":
    main()
