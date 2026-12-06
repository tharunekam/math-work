"""Reaudit immutable original Actions ZIPs and their exact source, compiler and axiom receipts."""
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
import sys
from zipfile import ZipFile

ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def verify(root, row):
    path = root / row["path"]
    packet = path.read_bytes()
    git = sha1(b"blob " + str(len(packet)).encode() + b"\0" + packet).hexdigest()
    if (len(packet), "sha256:" + sha256(packet).hexdigest(), git) != (
            row["size"], row["digest"], row["verified_archive_blob"]):
        raise ValueError("original archive identity mismatch " + str(path))

    with ZipFile(path) as archive:
        if archive.testzip() is not None or len(archive.namelist()) != len(set(archive.namelist())):
            raise ValueError("invalid original ZIP member")
        if len(archive.namelist()) != row["entries_with_valid_crc"]:
            raise ValueError("original member count mismatch")
        commands = json.loads(archive.read("commands.json"))
        result = json.loads(archive.read("success.json"))
        names = archive.read("sources/modules.txt").decode().splitlines()
        if [r["module"] for r in commands] != names or len(names) != result["modules"] or result["exit"]:
            raise ValueError("incomplete original compiler sequence")
        if archive.read("evidence-commit.txt").decode().strip() != row["source_commit"]:
            raise ValueError("wrong original checkout")
        if archive.read("formal-commit.txt").decode().strip() != row["formal"]:
            raise ValueError("wrong original dependency commit")
        if archive.read("lean-version.txt").decode().strip() != row["lean"]:
            raise ValueError("wrong original compiler")
        seen = {}
        for step in commands:
            name = step["module"]
            src = archive.read("sources/" + name + ".lean")
            log = archive.read(name + ".log").decode()
            if (step["exit"] or "-DwarningAsError=true" not in step["command"]
                    or not re.fullmatch("[0-9a-f]{64}", step["olean_sha256"])
                    or sha256(src).hexdigest() != step["source_sha256"]
                    or re.search(rb"\b(sorry|admit|axiom|sorryAx|native_decide)\b", src)
                    or any(token in log for token in ("sorryAx", "warning:", "error:"))):
                raise ValueError("unclean source or original command " + name)
            declarations = {}
            for full, axioms in re.findall(
                    r"'([\w.]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log):
                values = sorted(a.strip() for a in axioms.split(",") if a.strip())
                if full in seen or set(values) - ALLOWED:
                    raise ValueError("invalid original axiom report " + full)
                seen[full] = declarations[full] = values
            if declarations != {k: sorted(v) for k, v in step["axioms"].items()}:
                raise ValueError("compiler and stored declaration inventories differ")
        if seen != row["standard_only_theorems"] or len(seen) != result["theorems"]:
            raise ValueError("final declarations differ")
        exact = f'Fleet687.Exact{row["cutoff"]}.exact_on_interval'
        if exact not in seen:
            raise ValueError("the exact canonical interval export is missing")
    return {"cutoff": row["cutoff"], "modules": len(commands), "axiom_reports": len(seen)}


if __name__ == "__main__":
    root = Path(sys.argv[1]).resolve()
    with open(Path(__file__).with_name("canonical-101-103-107-independent.json")) as stream:
        rows = json.load(stream)["originals"]
    print(json.dumps([verify(root, row) for row in rows], indent=2))
