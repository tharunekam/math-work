"""Archive the exact partial kernel result after validating all accepted sources and the timeout."""
from hashlib import sha1, sha256
from io import BytesIO
import base64
import json
import subprocess
from zipfile import ZipFile

REPO = "tharunekam/math-work"
BRANCH = "research/math-fleet/w843"
BASE = "research/math-fleet/workers/w843/verification/"
RUN = 47579644661
ARTIFACT = 15961154378
SOURCE = "e9feecae858004528d47f543eae86ea3c4d54c89"
DIGEST = "9f6d4eeb5893842c5f4e72589714b2e59f6d4090f6ce9778dc84c83c29c6f193"
KERNEL = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
CORE_NAMES = [
    "avoidsOdd_of_check", "bounded_embedding", "bounded_rotated",
    "wheel_residue", "sound", "bounded_interval", "bounded_cut", "bounded_residues",
]


def gh(route, payload=None):
    command = ["gh", "api", "repos/" + REPO + "/" + route]
    if payload is None:
        return json.loads(subprocess.check_output(command))
    return json.loads(subprocess.check_output(
        [*command, "--method", "POST", "--input", "-"],
        input=json.dumps(payload).encode(),
    ))


def git_blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main():
    meta = gh("actions/artifacts/" + str(ARTIFACT))
    if meta["digest"] != "sha256:" + DIGEST or meta["workflow_run"]["id"] != RUN or \
            meta["workflow_run"]["head_sha"] != SOURCE:
        raise ValueError("incorrect original Actions archive")
    packet = subprocess.check_output(["gh", "api", "repos/" + REPO + "/actions/artifacts/" + str(ARTIFACT) + "/zip"])
    if len(packet) != 83961 or sha256(packet).hexdigest() != DIGEST:
        raise ValueError("incorrect ZIP bytes")
    accepted_modules = ["Component"] + ["Case" + str(gap) for gap in range(1, 8)]
    with ZipFile(BytesIO(packet)) as archive:
        if archive.testzip() is not None:
            raise ValueError("damaged ZIP member")
        report = json.loads(archive.read("kernel.json"))
        manifest = json.loads(archive.read("manifest.json"))
        if report["worker_commit"] != SOURCE or report["kernel"] != KERNEL or report["complete"] is not False:
            raise ValueError("unexpected original result scope")
        if "version 4.33.1" not in report["lean_version"] or KERNEL not in report["lean_version"]:
            raise ValueError("unexpected original kernel version")
        if set(report["modules"]) != set(accepted_modules + ["Case8"]):
            raise ValueError("unexpected original module coverage")
        for module in accepted_modules + ["Case8"]:
            row = report["modules"][module]
            body = archive.read("sources/" + module + ".lean")
            if row["source_sha256"] != sha256(body).hexdigest() or row["source_git_blob"] != git_blob(body):
                raise ValueError("source digest differs for " + module)
            expected_blob = manifest["core_blob"] if module == "Component" else next(
                case["lean_blob"] for case in manifest["cases"] if case["gap"] == int(module[4:]))
            if git_blob(body) != expected_blob:
                raise ValueError("immutable manifest differs for " + module)
            if row["command"][1:] != ["-DwarningAsError=true", "-o", module + ".olean", module + ".lean"]:
                raise ValueError("unexpected exact compiler command for " + module)
            if module == "Case8":
                if row["exit"] is not None or row["timeout_seconds"] != 5400:
                    raise ValueError("unexpected original timeout record")
                continue
            if row["exit"] != 0 or row["stderr"] or not row["objects"]:
                raise ValueError("original accepted module was incomplete")
            declarations = ["Fleet687.Component." + name for name in CORE_NAMES] if module == "Component" else [
                "Fleet687.Component." + module + "." + name
                for name in ("upper_in_normalized_period", "upper", "attainable")
            ]
            if set(row["axioms"]) != set(declarations):
                raise ValueError("incomplete axiom report for " + module)
            if any(set(values) - {"propext", "Quot.sound"} for values in row["axioms"].values()):
                raise ValueError("unexpected original axiom for " + module)
            if json.loads(archive.read(module + ".json")) != row:
                raise ValueError("module receipt differs for " + module)
        if not report["error"].startswith("TimeoutExpired"):
            raise ValueError("unexpected original failure diagnostic")
    blob=gh("git/blobs",{"content":base64.b64encode(packet).decode(),"encoding":"base64"})["sha"]
    if blob!=sha1(b"blob "+str(len(packet)).encode()+b"\0"+packet).hexdigest():raise ValueError("wrong archived blob")
    path=BASE+"components-1-through-7-original.zip"
    for _ in range(4):
        head=gh("git/ref/heads/"+BRANCH)["object"]["sha"]
        found=subprocess.run(["gh","api",f"repos/{REPO}/contents/{path}?ref={head}"],capture_output=True)
        if found.returncode==0:
            if json.loads(found.stdout)["sha"]!=blob:raise ValueError("existing receipt differs")
            print(json.dumps({"original":ARTIFACT,"git_blob":blob,"head":head,"status":"already archived","accepted_modules":accepted_modules,"timeout_module":"Case8"}))
            return
        if "404" not in found.stderr.decode():raise RuntimeError("cannot establish that the path is unused")
        tree=gh("git/commits/"+head)["tree"]["sha"]
        tree=gh("git/trees",{"base_tree":tree,"tree":[{"path":path,"type":"blob","mode":"100644","sha":blob}]})["sha"]
        new=gh("git/commits",{"parents":[head],"tree":tree,"message":"Archive exact Component and gap 1–7 acceptance with the Case8 timeout; 0 proof placeholders"})["sha"]
        payload=json.dumps({"sha":new,"force":False}).encode()
        changed=subprocess.run(["gh","api","--method","PATCH",f"repos/{REPO}/git/refs/heads/{BRANCH}","--input","-"],input=payload,capture_output=True)
        if changed.returncode:
            if gh("git/ref/heads/"+BRANCH)["object"]["sha"]!=head:continue
            raise RuntimeError("guarded non-force update failed")
        actual=gh("git/ref/heads/"+BRANCH)["object"]["sha"]
        if gh("contents/"+path+"?ref="+actual)["sha"]!=blob:raise ValueError("archive readback differs")
        print(json.dumps({"original":ARTIFACT,"git_blob":blob,"head":actual,"commit":new,"status":"archived","accepted_modules":accepted_modules,"timeout_module":"Case8"}))
        return
    raise RuntimeError("concurrent worker updates prevented the exact archive")


if __name__=="__main__":
    main()
