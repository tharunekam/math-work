"""Inventory byte-matched Lean objects inside the later original W160 archives."""
import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\x00"+data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("zip_directory", type=Path)
    parser.add_argument("result", type=Path)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    sources = json.loads((here / "modules.json").read_bytes())["modules"]
    manifest = json.loads((here / "origins.json").read_bytes())
    sources.update({name: row["git_blob"] for name, row in manifest["shared_sources"].items()})
    archive_info = json.loads((here / "artifacts.json").read_bytes())
    eligible = {row["artifact"] for row in archive_info["newer_candidates"]}
    scanned = []
    for item in archive_info["artifacts"]:
        if item["id"] not in eligible:
            continue
        path = args.zip_directory / (str(item["id"])+".zip")
        if not path.is_file():
            continue
        if path.stat().st_size != item["bytes"] or sha(path.read_bytes()) != item["sha256"]:
            raise ValueError(str(path))
        with ZipFile(path) as z:
            members = set(z.namelist())
            if len(members) != len(z.namelist()) or z.testzip() is not None:
                raise ValueError(str(path))
            checks = {}
            for line in z.read("SHA256SUMS").decode().splitlines():
                digest, name = line.split("  ", 1)
                if name in checks:
                    raise ValueError(name)
                checks[name] = digest
            module_status = json.loads(z.read("module-statuses.json")) if "module-statuses.json" in members else {}
            found = {}
            for name, expected in sources.items():
                lean = "sources/"+name+".lean"
                obj = "objects/"+name+".olean"
                if lean not in members or obj not in members:
                    continue
                text = z.read(lean)
                if git_blob(text) != expected:
                    continue
                if sha(text) != checks[lean] or sha(z.read(obj)) != checks[obj]:
                    raise ValueError(name)
                rec = module_status.get(name)
                if rec is not None and (not rec.get("ok") or rec.get("object_sha256") != checks[obj]):
                    continue
                family = {p: checks[p] for p in sorted(members) if p == obj or p.startswith(obj+".")}
                for p,digest in family.items():
                    if sha(z.read(p)) != digest:
                        raise ValueError(p)
                found[name] = {"original_source_git":expected, "digests":family,
                               "native_module_status_present":rec is not None}
            package_file = "actual-package-revisions.json"
            packages = json.loads(z.read(package_file)) if package_file in members else None
            if packages is not None and any(packages.get(k) != v for k,v in manifest["packages"].items()):
                raise ValueError("package revisions differ")
            scanned.append({"artifact":item["id"], "run":item["run"], "source_matched_objects":found,
                            "package_revisions_matched":packages is not None})
    value=json.dumps(scanned,sort_keys=True,indent=2)+"\n"
    if args.result.exists() and args.result.read_text()!=value:
        raise ValueError("existing report differs")
    args.result.write_text(value)
    print("Scanned", len(scanned), "authenticated archives.")


if __name__ == "__main__":
    main()
