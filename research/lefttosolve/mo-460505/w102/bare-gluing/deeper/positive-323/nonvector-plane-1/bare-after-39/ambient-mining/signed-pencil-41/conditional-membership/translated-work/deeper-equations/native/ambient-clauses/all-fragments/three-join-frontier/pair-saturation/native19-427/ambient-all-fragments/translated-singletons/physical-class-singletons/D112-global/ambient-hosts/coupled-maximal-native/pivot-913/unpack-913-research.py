"""Unpack and reproduce the pivot-913 finite research receipts from a W102 checkout."""
import argparse
import base64
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import zlib


def digest(data):
    return hashlib.sha256(data).hexdigest()


def save(path, data, expected=None):
    if expected is not None and digest(data)!=expected:
        raise ValueError(f"checksum mismatch for {path.name}")
    if path.exists():
        if path.read_bytes()!=data:raise ValueError(f"existing file differs: {path}")
    else:
        path.write_bytes(data)


def main():
    directory=Path(__file__).resolve().parent
    p=argparse.ArgumentParser()
    p.add_argument("output",type=Path)
    p.add_argument("--ambient-dir",type=Path,default=directory.parents[1])
    p.add_argument("--check",action="store_true",help="build the original host geometry and replay all six witnesses and 79,439 alternatives")
    args=p.parse_args();target=args.output.resolve();target.mkdir(parents=True,exist_ok=True)
    ambient=args.ambient_dir.resolve()
    native=json.loads((directory/"pivot-913-all-singleton-receipt.json").read_text())
    for name,record in native["files"].items():
        save(target/name,gzip.decompress(base64.b64decode(record["gzip_base64"],validate=True)),record["sha256_uncompressed"])
    proof=json.loads((directory/"694-native-guarded-proofs.json").read_text())
    data=zlib.decompress(base64.b64decode(proof["proof_json_zlib_base64"],validate=True))
    save(target/"guarded-native-conflicts-full.json",data,proof["proof_sha256"])
    signed=proof["native_mark_input"]
    save(target/"current-913-marks.tsv",zlib.decompress(base64.b64decode(signed["zlib_base64"],validate=True)),signed["sha256"])
    selections=json.loads((directory/"six-base-constructive.json").read_text())["six_cases"]
    for case in selections:
        i=case["base"]
        save(target/f"walk-base-{i}.json",(json.dumps(case["witness"],indent=2)+"\n").encode())
        seed={"chosen_by_group":case["initial"]}
        save(target/f"singleton-base-{i}.json",(json.dumps(seed)+"\n").encode())
    if not args.check:return
    cap=json.loads((ambient/"D112-cap-master.json").read_text())
    old=zlib.decompress(base64.b64decode(cap["bitmask_zlib_base64"],validate=True))
    save(target/"prior-cap.bin",old,"44fc74ebae28925564546403cdf6ae1924d2a9d0036f8b45a8d0eeb6481de7be")
    for f in ["D112-signed.txt","D112-compulsory-host.txt"]:
        save(target/f,(ambient/f).read_bytes())
    with tempfile.TemporaryDirectory(dir=target) as scratchdir:
        scratch=Path(scratchdir);binary=scratch/"enumerate"
        subprocess.run(["g++","-std=c++17","-O2",str(ambient/"enumerate-host-domain.cpp"),"-o",str(binary)],check=True)
        subprocess.run([str(binary),str(target/"prior-cap.bin"),str(target/"D112-signed.txt"),
                        "domain.u16","carriers.u16",str(target/"D112-compulsory-host.txt"),"--joint-hosts"],cwd=scratch,check=True)
        save(target/"domain.u16",(scratch/"domain.u16").read_bytes(),native["domain_sha256"])
        if digest((scratch/"carriers.u16").read_bytes())!=native["carriers_sha256"]:
            raise ValueError("signed-carrier table mismatch")
    for case in selections:
        i=case["base"];verified=subprocess.check_output([sys.executable,str(directory/"verify-native-selection.py"),f"walk-base-{i}.json"],cwd=target)
        if json.loads(verified)!=case["audit"]:raise ValueError(f"witness {i} failed direct replay")
    verified=subprocess.check_output([sys.executable,str(directory/"verify-guarded-native-conflicts.py")],cwd=target)
    if json.loads(verified)!=proof["original_coordinate_cold_audit"]:raise ValueError("guarded replay disagrees")
    print(json.dumps({"condition":"sample 323, D112=1637, maximal pivot 913","six_bounded_native_witnesses":[x["run"]["best"] for x in selections],"guarded_replay":json.loads(verified)},sort_keys=True))


if __name__=="__main__":main()
