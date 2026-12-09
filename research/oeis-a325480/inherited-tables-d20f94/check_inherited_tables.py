#!/usr/bin/env python3
"""Replay every packed record directly from the author's exact immutable Lean source."""
import argparse
import ast
import hashlib
import io
import json
import math
from pathlib import Path
import re
import subprocess
import tarfile

COMMIT = "6b74b5e3c7c09f3e1ca641043cdd518eb33cb97a"
ARCHIVE = "research/math-fleet/workers/w9061626/experiments/coset-words/word-certificate-checkpoint.tar.gz"
BUNDLE_HASH = "de9d945601f2a8012c1bce02c52ee0fea46e01f72a55e92c790d8487cac3eb77"
SOURCE_HASH = "4e420bba41ffc8ff898d75b7e65479129c5b3cb9f91940dacf7c370c9414a16d"

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", nargs="?", type=Path, help="extracted Owner36InheritedAuthenticator.lean")
parser.add_argument("--repo", type=Path, help="math-work Git checkout containing the pinned commit")
args = parser.parse_args()
if (args.source is None) == (args.repo is None):
    parser.error("supply either the extracted Lean source or --repo CHECKOUT")
if not __debug__:
    parser.error("run Python without optimization so every comparison is active")
if args.source is None:
    bundle = subprocess.check_output(["git", "-C", str(args.repo), "show", f"{COMMIT}:{ARCHIVE}"])
    assert hashlib.sha256(bundle).hexdigest() == BUNDLE_HASH
    with tarfile.open(fileobj=io.BytesIO(bundle), mode="r:gz") as packet:
        raw_source = packet.extractfile("Owner36InheritedAuthenticator.lean").read()
else:
    raw_source = args.source.read_bytes()
assert hashlib.sha256(raw_source).hexdigest() == SOURCE_HASH
data = raw_source.decode()

def section(name):
    return re.split(r"\n(?:(?:private )?def|theorem|structure) ", data.split("def "+name+" :",1)[1],1)[0]

def branch_table(name):
    output = {}
    for line in section(name).splitlines():
        owner = re.fullmatch(r"  \| (\d+), m => match m with", line)
        row = re.fullmatch(r"    \| (\d+) => (.*)", line)
        if owner:
            first = int(owner[1])
        if row:
            output[first, int(row[1])] = ast.literal_eval(row[2])
    return output

def packed_records(name):
    raw = section(name)
    head, raw = raw.split("⟨",1)[1].split(",#[",1)
    count, width, value_bits, buckets, bucket_mul, slot_mul, disp_width = map(int,head.split(','))
    packed_displacements, raw = raw.split("],#[",1)
    displacements = ast.literal_eval("["+packed_displacements+"]")
    blocks = ast.literal_eval("["+raw.split("]⟩",1)[0]+"]")
    items = []
    for i in range(count):
        record = blocks[i//16] >> (i%16*width) & ((1<<width)-1)
        key, value = divmod(record,1<<value_bits)
        bucket = key*bucket_mul%2305843009213693951%buckets
        offset = displacements[bucket//16] >> (bucket%16*disp_width) & ((1<<disp_width)-1)
        slot = offset-count if offset >= count else (key*slot_mul%2305843009213693951%count+offset)%count
        assert i == slot
        items.append((key,value))
    return items

ranks = branch_table("getRank")
mult = branch_table("multiplier")
candidates = branch_table("candidates")
fields = ast.literal_eval(section("certifiedRankFields").split(":=",1)[1].strip())
pool = ast.literal_eval(section("maskPool").split("#",1)[1].split("]",1)[0]+"]")

def rank(period,word,residue):
    raw = word >> (11*residue) & 2047
    return (period-raw)%period if raw < period else None

field_cells = 0
for p,m in fields:
    period,word = ranks[p,m]
    for i in range(m):
        old=rank(period,word,i)
        assert rank(period,word,mult[p,m]*i%m) == (None if old is None else (old+1)%period)
        field_cells+=1
normal = packed_records("normalDictionary")
for key,value in normal:
    p,m,b=key>>20,key>>10&1023,key&1023
    assert b == pow(mult[p,m],value&1023,m)*(value>>10)%m
masks = packed_records("maskDictionary")
mask_cells = singles = pairs = 0
for key, index in masks:
    stage,size,p=key>>59,key>>50&511,key>>45&31
    m,r,n,s,phase=key>>35&1023,key>>25&1023,key>>15&1023,key>>5&1023,key&31
    values=candidates[stage,size]
    assert len(values)==size
    t,word=ranks[p,m]; mask=0
    if n:
        pairs += 1
        z,word2=ranks[p,n]; g=math.gcd(t,z)
    else:
        singles += 1
    for i,u in enumerate(values):
        x=rank(t,word,r*u%m)
        if n:
            y=rank(z,word2,s*u%n)
            forbidden=x is not None and y is not None and (x+phase)%g != y%g
        else:
            forbidden=x is None
        if forbidden:
            mask |= 1 << i
    mask_cells += len(values)
    assert pool[index]==mask,(key,index)
print(json.dumps({'source_sha256':SOURCE_HASH,'field_count':len(fields),
                  'field_residues':field_cells,'normal_records':len(normal),'mask_records':len(masks),
                  'single_masks':singles,'pair_masks':pairs,'cofactor_membership_bits':mask_cells,
                  'hash_addresses_checked':len(normal)+len(masks),'result':'all matched'},indent=2))
