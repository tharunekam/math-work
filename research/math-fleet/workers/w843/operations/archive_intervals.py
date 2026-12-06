"""Verify and preserve the original exact interval archives at cutoffs 101, 103 and 107."""
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
from runpy import run_path
import subprocess
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
SHARED = run_path(str(HERE / "archive_worker_receipt.py"))
BASE = "research/math-fleet/workers/w843/verification/"
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"


def read_proof(packet, pin):
    with ZipFile(BytesIO(packet)) as z:
        if z.testzip() is not None or len(z.namelist()) != len(set(z.namelist())):
            raise ValueError("invalid ZIP or repeated member")
        def txt(name):
            return z.read(name).decode("utf-8")
        def data(name):
            return json.loads(z.read(name))
        cutoff = str(pin["cutoff"])
        if (txt("evidence-commit.txt").strip() != pin["source"] or txt("formal-commit.txt").strip() != FORMAL
                or KERNEL not in txt("lean-version.txt") or "version 4.33.1" not in txt("lean-version.txt")):
            raise ValueError("incorrect repository or Lean environment")
        if sha256(z.read("certificate" + cutoff + ".json")).hexdigest() != pin["certificate_sha256"]:
            raise ValueError("original finite certificate differs")
        integers = data("finite-integers.json")
        if (integers["certificate_sha256"] != pin["certificate_sha256"] or integers["Y"] != pin["Y"]
                or integers["proof"]["leaves"] != pin["leaves"] or integers["proof"]["least_margin"] < 1):
            raise ValueError("integer certificate result differs")
        names = txt("sources/modules.txt").splitlines()
        commands = data("commands.json")
        if len(names) != pin["modules"] or len(set(names)) != len(names) or names[-1] != "Exact"+cutoff:
            raise ValueError("incomplete module sequence")
        if [row["module"] for row in commands] != names:
            raise ValueError("compiler commands do not cover every module in order")
        hashes = {}
        for line in txt("generated" + cutoff + ".sha256").splitlines():
            digest, name = line.split(maxsplit=1)
            name = name.lstrip("*")
            if name in hashes or sha256(z.read("sources/" + name)).hexdigest() != digest:
                raise ValueError("generated source checksum differs")
            hashes[name] = digest
        if set(hashes) != {"modules.txt", *(name+".lean" for name in names)}:
            raise ValueError("unexpected generated file manifest")
        reports = {}
        for row in commands:
            name = row["module"]
            cmd = row["command"]
            log = txt(name + ".log")
            if (row["exit"] != 0 or cmd[:3] != ["lean", "-j1", "-DwarningAsError=true"]
                    or row["source_sha256"] != hashes[name+".lean"]
                    or not re.fullmatch("[0-9a-f]{64}", row["olean_sha256"])
                    or any(message in log for message in ("warning:", "error:", "sorryAx"))):
                raise ValueError("invalid original compiler record for " + name)
            if set(reports) & set(row["axioms"]):
                raise ValueError("duplicated declaration receipt")
            for theorem, axioms in row["axioms"].items():
                match = re.findall("'" + re.escape(theorem) +
                    r"' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", log)
                if len(match) != 1 or {a.strip() for a in match[0].split(",") if a.strip()} != set(axioms):
                    raise ValueError("actual compiler output disagrees for " + theorem)
            reports.update(row["axioms"])
        expected = {k:sorted(v) for k,v in pin["axioms"].items()}
        if reports != expected or any(set(a)-{"propext","Classical.choice","Quot.sound"} for a in reports.values()):
            raise ValueError("axiom receipt inventory differs")
        if data("success.json") != {"modules":len(names),"exit":0,"theorems":len(reports)}:
            raise ValueError("unsuccessful or incomplete actual checker result")
        return {"modules":len(names),"theorems":len(reports),"certificate_sha256":pin["certificate_sha256"]}


def preserve(pin):
    archive = pin["archive"]
    meta = SHARED["gh"]("actions/artifacts/" + str(archive["id"]))
    if (meta["digest"] != archive["digest"] or meta["size_in_bytes"] != archive["bytes"]
            or meta["workflow_run"]["id"] != pin["run"] or meta["workflow_run"]["head_sha"] != pin["source"]):
        raise ValueError("GitHub artifact provenance differs")
    packet = subprocess.check_output(["gh","api","repos/"+SHARED["REPO"]+"/actions/artifacts/"+str(archive["id"])+"/zip"])
    if len(packet) != archive["bytes"] or "sha256:"+sha256(packet).hexdigest() != archive["digest"]:
        raise ValueError("original artifact bytes differ")
    verdict = read_proof(packet,pin)
    path = BASE + "canonical-" + str(pin["cutoff"]) + "-original-" + str(pin["run"]) + ".zip"
    print(json.dumps({"verified": pin["run"], "job": pin["job"], **verdict}, sort_keys=True), flush=True)
    return SHARED["preserve"](packet,archive["id"],path,
        f"W843 Erdős 687: preserve original {pin['modules']}-module canonical bound at cutoff {pin['cutoff']}")


def main():
    pins = json.loads((HERE / "accepted-interval-archives.json").read_bytes())
    failed = []
    for pin in pins:
        try:
            print(json.dumps(preserve(pin), sort_keys=True), flush=True)
        except Exception as error:
            failed.append(pin["run"])
            print(json.dumps({"run":pin["run"],"error":type(error).__name__+": "+str(error)}, sort_keys=True),flush=True)
    if failed:
        raise SystemExit("Incomplete archive operations: " + str(failed))


if __name__ == "__main__":
    main()
