"""Recover the exact final receipts following the completed independent cutoff-137 integer check."""
from base64 import b64encode
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import subprocess
from zipfile import ZipFile

RUN = 47624276644
JOB = 146002086456
ARTIFACT = 15984917016
DIGEST = "34fc22302d7524a57fd7a73211dea9fbbf3073f42391b71de0b648ff7a68ad57"
EXPANDED = "162216b67d7035f9cc5c5fd4eb57adb9c05ac753888856327eaa3985527c488f"


def original(files, name):
    matches = [p for p in files.namelist() if p == name or p.endswith("/" + name)]
    if len(matches) != 1:
        raise ValueError("missing or repeated original entry: " + name)
    return files.read(matches[0])


def main():
    out = Path("original137")
    out.mkdir()
    repo = os.environ["GITHUB_REPOSITORY"]
    metadata = json.loads(subprocess.check_output(["gh", "api", f"repos/{repo}/actions/artifacts/{ARTIFACT}"]))
    if metadata["workflow_run"]["id"] != RUN or metadata["digest"] != "sha256:" + DIGEST:
        raise ValueError("unexpected original artifact metadata")
    payload = subprocess.check_output(["gh", "api", f"repos/{repo}/actions/artifacts/{ARTIFACT}/zip"])
    if len(payload) != 31971786 or sha256(payload).hexdigest() != DIGEST:
        raise ValueError("original ZIP bytes diverged")
    with ZipFile(BytesIO(payload)) as files:
        if files.testzip() is not None:
            raise ValueError("corrupt archive member")
        raw = {name: original(files, name) for name in
               ["manifest.json", "integer-replay.json", "verified137-bigint.json", "expanded.json"]}
        manifest, integers, bigint = [json.loads(raw[name]) for name in
                                      ["manifest.json", "integer-replay.json", "verified137-bigint.json"]]
        if sha256(raw["expanded.json"]).hexdigest() != EXPANDED or manifest["expanded_sha256"] != EXPANDED:
            raise ValueError("the original expanded source changed")
        bigint["primorial"] = int(bigint["primorial"])
        bigint["consecutive_units"] = list(map(int, bigint["consecutive_units"]))
        if integers.pop("certificate_sha256") != EXPANDED or integers != bigint:
            raise ValueError("integer and BigInt results differ")
        if (manifest["cutoff"], manifest["length"], manifest["explicit_leaves"], manifest["expanded_leaves"]) != (137, 388, 29576, 113947):
            raise ValueError("unexpected finite certificate size")
        for entry in manifest["representatives"]:
            row = original(files, "profiles/" + entry["label"] + ".json")
            if len(row) != entry["bytes"] or sha256(row).hexdigest() != entry["sha256"]:
                raise ValueError("source representative differs")
    for name in ("manifest.json", "integer-replay.json", "verified137-bigint.json"):
        (out / name).write_bytes(raw[name])
        print(json.dumps({"file": name, "sha256": sha256(raw[name]).hexdigest(),
                          "base64": b64encode(raw[name]).decode()}), flush=True)
    result = {"run": RUN, "job": JOB, "artifact": ARTIFACT, "original_zip_sha256": DIGEST,
              "expanded_sha256": EXPANDED, "expanded_leaves": manifest["expanded_leaves"],
              "original_final_ref_update": "failed after both mathematical checks and complete reconstruction",
              "recovered_originals": ["manifest.json", "integer-replay.json", "verified137-bigint.json"]}
    (out / "recovery.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
