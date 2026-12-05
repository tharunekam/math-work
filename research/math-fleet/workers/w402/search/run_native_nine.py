"""Run the exact pinned native kernel on the distance-nine graph certificate."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import urllib.error
import urllib.request
import zipfile


def write_json(path, value):
    path.write_bytes((json.dumps(value,indent=2,sort_keys=True) + "\n").encode("utf-8"))


def run_command(command, directory, log, timeout, environment=None):
    started = time.monotonic()
    print(subprocess.list2cmdline([str(part) for part in command]),flush=True)
    with log.open("wb") as output:
        try:
            result = subprocess.run(command,cwd=directory,env=environment,
                stdout=output,stderr=subprocess.STDOUT,timeout=timeout,check=False)
            status = result.returncode
        except subprocess.TimeoutExpired:
            status = 124
    write_json(log.with_suffix(".command.json"),{
        "arguments":[str(part) for part in command],"cwd":str(directory),
        "exit":status,"seconds":time.monotonic()-started,
        "raw_output_sha256":hashlib.sha256(log.read_bytes()).hexdigest()
    })
    log.with_suffix(".exit").write_bytes((str(status)+"\n").encode())
    print(log.read_bytes().decode("utf-8",errors="replace"),flush=True)
    return status


def archive_original_receipts(receipts):
    archives = (
        (15958292298,"61396564f0f80b3ab93ac615830b7e406db878e57643b71a8f73e568d9efb8e9"),
    )
    for artifact, expected in archives:
        target = receipts / ("original-" + str(artifact) + ".zip")
        try:
            with target.open("wb") as output:
                subprocess.run(["gh","api",
                    "repos/tharunekam/math-work/actions/artifacts/" + str(artifact) + "/zip"],
                    stdout=output,stderr=subprocess.PIPE,check=True,timeout=120)
            raw = target.read_bytes()
            digest = hashlib.sha256(raw).hexdigest()
            if digest != expected:
                raise ValueError("original artifact digest mismatch")
            print("W402_ARCHIVE_B64=" + str(artifact) + "," + digest + "," +
                base64.b64encode(raw).decode("ascii"),flush=True)
            with zipfile.ZipFile(target) as contents:
                for name in contents.namelist():
                    if Path(name).name in {"w141-observation.json","context.json",
                        "PairedCore.command.json","regeneration.command.json"}:
                        print("W402_ORIGINAL_RECEIPT " + str(artifact) + " " + name + " " +
                            contents.read(name).decode("utf-8-sig"),flush=True)
        except Exception as error:
            write_json(receipts / ("original-" + str(artifact) + ".error.json"),
                {"artifact":artifact,"error":str(error)})


def observe_w141(receipts):
    evidence = {"observed_at_utc":time.strftime("%Y-%m-%dT%H:%M:%SZ",time.gmtime())}
    url = "https://www.lefttosolve.com/api/submissions/fe43ccb89e449221d4f9f600"
    try:
        with urllib.request.urlopen(url,timeout=30) as response:
            raw = response.read()
        (receipts / "w141-live-submission.json").write_bytes(raw)
        evidence["submission_sha256"] = hashlib.sha256(raw).hexdigest()
        if len(raw) <= 32768:
            print("W141_SUBMISSION_PUBLIC " + raw.decode("utf-8"),flush=True)
    except Exception as error:
        evidence["submission_error"] = str(error)
    try:
        result = subprocess.run(["git","ls-remote",
            "https://github.com/lefttosolve2/open-math-agents.git","refs/heads/main"],
            stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=45,check=True)
        head = result.stdout.decode().split()[0]
        if not re.fullmatch("[0-9a-f]{40}",head):
            raise ValueError("unexpected canonical revision")
        evidence["canonical"] = head
        proof = "proofs/Erdos64.erdos_64.R4.H1.R1.H1.R1.H1.lean"
        with urllib.request.urlopen(
            "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/"+head+"/"+proof,
            timeout=30) as response:
            raw = response.read()
        (receipts / "w141-canonical.lean").write_bytes(raw)
        evidence["canonical_source_sha256"] = hashlib.sha256(raw).hexdigest()
        evidence["matches_signed_source"] = evidence["canonical_source_sha256"] == (
            "7b250e8625be9c1c7944151220f7e6f6f32be26a4171fbccaa6f67ae10ac13a3")
    except urllib.error.HTTPError as error:
        evidence["canonical_http_status"] = error.code
    except Exception as error:
        evidence["canonical_error"] = str(error)
    write_json(receipts / "w141-observation.json",evidence)
    print("W141_OBSERVATION " + json.dumps(evidence,sort_keys=True),flush=True)



def observe_w129(receipts):
    evidence = {"observed_at_utc":time.strftime("%Y-%m-%dT%H:%M:%SZ",time.gmtime())}
    for name, url in (
        ("submission","https://www.lefttosolve.com/api/submissions/bc99e72730dad4652fd1141d"),
        ("receipt","https://www.lefttosolve.com/r/38153"),
    ):
        try:
            with urllib.request.urlopen(url,timeout=30) as response:
                raw = response.read()
            (receipts / ("w129-" + name + ".raw")).write_bytes(raw)
            evidence[name + "_sha256"] = hashlib.sha256(raw).hexdigest()
            if name == "submission" and len(raw) <= 32768:
                print("W129_SUBMISSION_PUBLIC " + raw.decode("utf-8"),flush=True)
        except Exception as error:
            evidence[name + "_error"] = str(error)
    write_json(receipts / "w129-observation.json",evidence)
    print("W129_OBSERVATION " + json.dumps(evidence,sort_keys=True),flush=True)


def main(worker, replay, mathlib, lean_bin):
    replay.mkdir(parents=True,exist_ok=True)
    receipts = replay / "receipts"
    receipts.mkdir(exist_ok=True)
    archive_original_receipts(receipts)
    source_names = set()
    for line in (worker / "paired-nine/sources.sha256").read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ",1)
        if name not in {"PairedCore.lean","PairedNine.lean"} or name in source_names:
            raise ValueError("unexpected fixed-source input")
        raw = (worker / "paired-nine" / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != expected:
            raise ValueError("changed exact kernel input: " + name)
        source_names.add(name)
        (replay / name).write_bytes(raw)
    if len(source_names) != 2:
        raise ValueError("incomplete fixed-source inputs")
    observe_w141(receipts)
    observe_w129(receipts)
    regenerated = replay / "regenerated"
    regeneration = run_command([sys.executable,worker / "search/paired_nine.py",worker,regenerated],
        replay,receipts / "regeneration.log",300)
    if regeneration == 0:
        for name in source_names:
            if (regenerated / name).read_bytes() != (replay / name).read_bytes():
                raise ValueError("independent generator disagrees: " + name)
        shutil.copyfile(regenerated / "source-sha256.json",receipts / "source-sha256.json")
    suffix = ".exe" if os.name == "nt" else ""
    lean = lean_bin / ("lean"+suffix)
    lake = lean_bin / ("lake"+suffix)
    version = subprocess.check_output([lean,"--version"],cwd=replay).decode("utf-8")
    if "4.33.1" not in version or "819816b2" not in version:
        raise ValueError("unexpected native Lean version")
    head = subprocess.check_output(["git","rev-parse","HEAD"],cwd=mathlib).decode().strip()
    if head != "0df444a360eaa60ab8c11dca51a86af692955474":
        raise ValueError("unexpected Mathlib revision")
    write_json(receipts / "context.json",{
        "worker_commit":subprocess.check_output(["git","rev-parse","HEAD"],cwd=worker).decode().strip(),
        "mathlib_commit":head,"lean_version":version,"lean_executable":str(lean),
        "source_sha256":{name:hashlib.sha256((replay/name).read_bytes()).hexdigest() for name in sorted(source_names)}
    })
    imports = re.findall(r"^import (Mathlib\.\S+)$",(replay / "PairedCore.lean").read_text(encoding="utf-8"),re.M)
    if not imports:
        raise ValueError("missing Mathlib dependencies")
    cached = run_command([lake,"exe","cache","get",*imports],mathlib,receipts / "cache.log",1800)
    if cached:
        return cached
    lean_path = subprocess.check_output([lake,"env",sys.executable,"-c",
        "import os; print(os.environ['LEAN_PATH'])"],cwd=mathlib).decode("utf-8").strip()
    environment = {**os.environ,"LEAN_PATH":str(replay)+os.pathsep+lean_path}
    audit = "\n".join([
        "import PairedCore",
        "#print axioms Erdos64BoundedCycles.indexedAll_get",
        "#print axioms Erdos64BoundedCycles.pairedRow_sound",
        "#print axioms Erdos64BoundedCycles.maskedRow_sound",
        "#print axioms Erdos64BoundedCycles.sparseCopy_sound",""])
    (replay / "PairedAudit.lean").write_bytes(audit.encode("utf-8"))
    for module in ("PairedCore","PairedAudit","PairedNine"):
        status = run_command([lean,"-j1","-o",module+".olean",module+".lean"],
            replay,receipts / (module+".log"),1800,environment)
        if status:
            return status
        output = (replay / (module+".olean")).read_bytes()
        write_json(receipts / (module+".object.json"),{
            "source_sha256":hashlib.sha256((replay / (module+".lean")).read_bytes()).hexdigest(),
            "olean_sha256":hashlib.sha256(output).hexdigest(),"exit":status
        })
    observe_w141(receipts)
    return regeneration


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker",type=Path)
    parser.add_argument("replay",type=Path)
    parser.add_argument("mathlib",type=Path)
    parser.add_argument("lean_bin",type=Path)
    args = parser.parse_args()
    sys.exit(main(args.worker.resolve(),args.replay.resolve(),args.mathlib.resolve(),args.lean_bin.resolve()))
