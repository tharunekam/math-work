"""Reassemble and check the exact 694 native C00 input modules for independent object verification."""
import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import lzma
from pathlib import Path
import tempfile
import urllib.request

from read_regional_objects import ARCHIVES, BRIDGE, RUNS, hash_file, sources

REGION = 0
PROOF_COMMIT = RUNS[REGION][2]
SOURCE = "research/math-fleet/workers/w113/bridge/H1C00-hosted-modules.tar.xz"
RAW = "https://raw.githubusercontent.com/tharunekam/math-work/" + PROOF_COMMIT + "/"
SIZE = 13305848
BRIDGE_SOURCE = "research/math-fleet/workers/w113/bridge/H1Bridge.lean.xz.b64"


def download(path):
    req=urllib.request.Request(RAW+path,headers={"User-Agent":"W113 independent original Lean source verifier"})
    with urllib.request.urlopen(req,timeout=65) as reply:
        return reply.read()


def reconstruct(dest):
    dest.parent.mkdir(parents=True,exist_ok=True)
    if dest.exists() and dest.stat().st_size == SIZE and hash_file(dest) == ARCHIVES[REGION]:
        return
    layout=json.loads(download(SOURCE+".parts.json"))
    if (layout["path"],layout["bytes"],layout["sha256"])!=(SOURCE,SIZE,ARCHIVES[REGION]):
        raise ValueError("Unrelated native C00 source archive manifest")
    if len(layout["parts"])!=34:
        raise ValueError("Wrong number of registered input parts")
    def part(entry):
        i,record=entry
        expected=f"{SOURCE}.part{i:03d}"
        if record["path"]!=expected:
            raise ValueError("Unexpected immutable source part")
        b=download(expected)
        if len(b)!=record["bytes"] or hashlib.sha256(b).hexdigest()!=record["sha256"]:
            raise ValueError("Damaged immutable C00 source part "+str(i))
        return b
    with tempfile.NamedTemporaryFile(dir=dest.parent,suffix=".assembling",delete=False) as assembled:
        temp=Path(assembled.name)
        try:
            digest=hashlib.sha256()
            with ThreadPoolExecutor(max_workers=3) as pool:
                for b in pool.map(part,enumerate(layout["parts"])):
                    digest.update(b);assembled.write(b)
            if assembled.tell()!=SIZE or digest.hexdigest()!=ARCHIVES[REGION]:
                raise ValueError("Wrong reassembled registered archive")
            assembled.flush()
            temp.replace(dest)
        finally:
            temp.unlink(missing_ok=True)


def check(dest,report):
    reconstruct(dest)
    manifest,bindings=sources(dest,REGION)
    encoded_bridge=download(BRIDGE_SOURCE).strip()
    bridge=lzma.decompress(base64.b64decode(encoded_bridge,validate=True))
    if hashlib.sha256(bridge).hexdigest()!=BRIDGE:
        raise ValueError("The registered independent H1Bridge source differs")
    assert len(bindings)==697 and len(manifest["modules"])==694 and bindings["H1Bridge"]==BRIDGE
    assert {"H1Cell00","H1C00Contexts","H1Bridge"}<=bindings.keys()
    rec={"caller_run":RUNS[REGION][0],"caller_commit":RUNS[REGION][1],"registered_proof_commit":PROOF_COMMIT,
         "registered_inputs_sha256":ARCHIVES[REGION],"original_lean_source_sha256":manifest["original_sha256"],
         "independent_leaf_modules":694,"physical_endpoint_leaves":9428,"certified_policies":138923,
         "expected_native_object_count":697,"independent_bridge_source":{"path":BRIDGE_SOURCE,"bytes":len(bridge),"sha256":BRIDGE},"source_sha256":bindings}
    report.parent.mkdir(parents=True,exist_ok=True)
    report.write_text(json.dumps(rec,sort_keys=True,indent=2)+"\n")
    return rec


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("sources",type=Path);ap.add_argument("report",type=Path)
    args=ap.parse_args()
    r=check(args.sources,args.report)
    print(r["expected_native_object_count"],r["registered_inputs_sha256"],r["original_lean_source_sha256"])
