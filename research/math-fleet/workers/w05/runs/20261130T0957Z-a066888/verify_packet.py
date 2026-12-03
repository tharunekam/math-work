"""Replay the finite certificate and verify its clean-head official evidence."""
import argparse
from hashlib import sha1, sha256
from math import isqrt
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent

def digest(b):
    return sha256(b).hexdigest()

def blob(b):
    return sha1(f"blob {len(b)}\0".encode()+b).hexdigest()

def read(name):
    return json.loads((ROOT/name).read_bytes())

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--git-checkout",type=Path)
    options = parser.parse_args()
    manifest = read("PACKET-MANIFEST.json")
    expected = manifest["files_excluding_this_manifest"]
    for rel, entry in expected.items():
        data = (ROOT/rel).read_bytes()
        assert (len(data),digest(data),blob(data)) == (entry["bytes"],entry["sha256"],entry["git_blob"])
    actual_files = {str(x.relative_to(ROOT)) for x in ROOT.rglob("*") if x.is_file()}
    assert actual_files == set(expected)|{"PACKET-MANIFEST.json"}
    pins,head,verdict = read("PINS.json"),read("CLEAN-HEAD-REVIEW.json"),read("verdict.json")
    cert,guard,official = read("INDEPENDENT-FINITE-REVIEW.json"),read("GUARD.json"),read("OFFICIAL-RECEIPT.json")
    route = head["file"]
    body = (ROOT/route).read_bytes()
    assert head["head"] == pins["candidate_head"] == guard["candidate_head"] == official["candidate_head"]
    assert digest(body) == official["staged_after_sha256"] == pins["proof_sha256"] == guard["submitted_content_prefix_sha256"]
    assert blob(body) == pins["candidate_git_blob"] and len(body)==1337
    pairs = [(int(n),int(w)) for n,w in re.findall(rb"^  \| (\d+) => (\d+)$",body,re.M)]
    assert [n for n,w in pairs] == list(range(1,41))
    primes = [True]*862
    primes[0:2] = [False,False]
    for d in range(2,isqrt(861)+1):
        if primes[d]:
            for m in range(d*d,862,d):
                primes[m] = False
    reconstructed = []
    for n,w in pairs:
        a,b = sum(range(n+1)),sum(range(n+2))
        assert a < w <= b and primes[w] and all(w % d for d in range(2,isqrt(w)+1))
        reconstructed.append([n,a,w,b,sum(primes[a+1:b+1])])
    assert reconstructed == cert["rows"]
    assert sum(x[-1] for x in reconstructed)==149 and reconstructed[-1][3]==861
    footer = "\nexample : _root_.OMA.R_oeis_a066888_R1.H1 := _root_.OMA.solution\n#print axioms OMA.solution\n"
    assert footer == guard["official_appended_text"]
    assert digest(body+footer.encode()) == guard["checked_submission_sha256"]
    assert verdict["target"]==pins["statement"] and verdict["theorem"]=="OMA.solution"
    assert official["exit_code"]==0 and verdict["verdict"]==official["verdict"]=="accepted"
    assert official["verdict_sha256"]==digest((ROOT/"verdict.json").read_bytes())
    assert verdict["log"]=="'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if options.git_checkout:
        env = {**os.environ,"GIT_NO_LAZY_FETCH":"1","GIT_ALLOW_PROTOCOL":"file"}
        def git(*args):
            return subprocess.check_output(["git","-C",str(options.git_checkout),*args],env=env)
        commit = pins["candidate_head"]
        assert git("show","-s","--format=%P",commit).decode().strip()==pins["base_head"]
        assert git("rev-parse",commit+"^{tree}").decode().strip()==pins["candidate_tree"]
        assert git("diff-tree","--no-commit-id","--name-status","-r",commit).decode().strip()=="A\t"+route
        assert git("show",commit+":"+route)==body
        for group in ("checker_git_blobs","data_git_blobs","merged_import_blobs"):
            for rel,expected in pins[group].items():
                assert git("rev-parse",commit+":"+rel).decode().strip()==expected
    print("Verified 40 exact prime witnesses, 149 interval primes, the official guard and the accepted verdict.")

if __name__=="__main__":
    main()
