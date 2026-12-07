"""Recover the accepted polynomial bound from the original native checker archive."""

import hashlib
import json
from pathlib import Path
import os
import shutil
from urllib.parse import urlsplit
from urllib.request import HTTPRedirectHandler, Request, build_opener
import sys
import zipfile


RUN = 47752557703
ARTIFACT = 16038823167
ZIP_SIZE = 2399180
ZIP_SHA256 = "5cbe70ca09c8fe3bdc7b57deadece7c761e28324e79cacc7ae01c44f178d0aa2"
REPOSITORY = "tharunekam/math-work"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class ArtifactRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        redirected = super().redirect_request(req, fp, code, msg, headers, newurl)
        if redirected is not None and urlsplit(req.full_url).netloc != urlsplit(newurl).netloc:
            redirected.remove_header("Authorization")
        return redirected


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main():
    reference, destination = map(Path, sys.argv[1:])
    expected = json.loads(reference.read_bytes())
    destination.mkdir(parents=True, exist_ok=True)
    archive = destination / "original.zip"
    request = Request(f"https://api.github.com/repos/{REPOSITORY}/actions/artifacts/{ARTIFACT}/zip",
                      headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"],
                               "Accept": "application/vnd.github+json"})
    with build_opener(ArtifactRedirect()).open(request, timeout=90) as response, archive.open("wb") as output:
        shutil.copyfileobj(response, output)
    raw = archive.read_bytes()
    if len(raw) != ZIP_SIZE or digest(raw) != ZIP_SHA256:
        raise ValueError("the downloaded archive differs from its original identity")
    with zipfile.ZipFile(archive) as z:
        if z.testzip() is not None:
            raise ValueError("CRC mismatch")
        names = z.namelist()
        if len(set(names)) != len(names):
            raise ValueError("duplicate member")
        contracts = [n for n in names if n.endswith("proofs/input-contract.json")]
        if len(contracts) != 1:
            raise ValueError("need exactly one original proof input contract")
        contract_path = contracts[0]
        root = contract_path[:-len("input-contract.json")]
        contract = json.loads(z.read(contract_path))
        complete = json.loads(z.read(root + "complete.json"))
        if complete["complete"] or complete["exit"] != 1:
            raise ValueError("the original stronger-degree job was incomplete")
        pins = {row["name"]: row for row in contract["modules"]}
        result = {}
        for name, logged in expected["module_results"].items():
            status = complete["modules"][name]
            if status["exit"] != logged["exit"]:
                raise ValueError("exit differs for " + name)
            if logged["exit"] != 0:
                continue
            report = json.loads(z.read(root + name + ".json"))
            src = z.read(root + "sources/" + name + ".lean")
            obj = z.read(root + name + ".olean")
            log = z.read(root + name + ".log")
            audited = {decl: sorted(axioms) for decl, axioms in logged["theorems"].items()}
            pin = pins[name]
            if (report["exit"] != 0 or "-DwarningAsError=true" not in report["command"]
                    or report["source"] != name + ".lean"
                    or report["sha256"] != digest(src) or pin["sha256"] != digest(src)
                    or pin["blob"] != git_blob(src) or report["olean_sha256"] != digest(obj)
                    or not obj or report["theorems"] != audited
                    or len(audited) != pin["expected_axiom_reports"]
                    or any(set(axioms) - ALLOWED_AXIOMS for axioms in audited.values())
                    or b"sorryAx" in log or b"error:" in log or b"warning:" in log):
                raise ValueError("inconsistent original source/object/verdict for " + name)
            result[name] = {
                "source": digest(src), "source_blob": git_blob(src), "object": digest(obj),
                "raw_log": digest(log), "command": report["command"], "theorems": audited,
            }
        count = sum(len(row["theorems"]) for row in result.values())
        theorem = "Fleet687.Bonferroni.Y_polynomial"
        if len(result) != 24 or count != 81 or theorem not in result["BlockPolynomial"]["theorems"]:
            raise ValueError("incomplete acceptance inventory")
    receipt = {
        "run": RUN, "artifact": ARTIFACT, "archive_sha256": ZIP_SHA256,
        "archive_size": ZIP_SIZE, "original_kernel": contract["kernel"],
        "original_mathlib": contract["mathlib"], "original_formal_conjectures": contract["canonical"],
        "accepted_modules": len(result), "accepted_axiom_reports": count,
        "theorem": theorem, "original_parent_job_exit": 1, "modules": result,
    }
    (destination / "verified.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(receipt))


if __name__ == "__main__":
    main()
