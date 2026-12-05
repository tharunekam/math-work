"""Replay the actual frame, modulus and rotation tables in the bounded W140 source."""
import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

p=argparse.ArgumentParser(description=__doc__)
for key in ("source", "cnf", "trace", "checker", "decoder"):
    p.add_argument(key,type=Path)
p.add_argument("--pool",required=True,type=Path)
p.add_argument("--exact",required=True,type=Path)
p.add_argument("--blocks",required=True,type=Path)
args=p.parse_args()
os.environ.update(W140_EXACT_TOOLS=str(args.exact.resolve()),W140_BLOCK_TOOLS=str(args.blocks.resolve()),
                  W140_REFERENCE_VALIDATOR=str(args.exact.resolve() / 'validate.py'))
for directory in (args.pool,args.exact,args.blocks):
    sys.path.insert(0,str(directory.resolve()))
from inputs import array
here=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("verify_geometric_base",here/"frame_geometry.py")
geometry=importlib.util.module_from_spec(spec)
sys.modules["verify_geometric_base"]=geometry
spec.loader.exec_module(geometry)
import pure_replay
from verify_pure_blocks import verify

s=args.source.read_text()
prime=int(re.search(r"let residue := mask % (\d+)",s)[1])
frames=array(s,"pivotFrames")
def pivot(mask):
    r=mask%prime
    return (frames[r//16]>>(10*(r%16)))%1024
for i in range(577):
    if pivot(1<<i)!=i:
        raise ValueError(f"roundtrip failed for pivot {i}")
rot=int(re.search(r"let rotate := \(\((0x[\da-f]+) : Nat\) >>> \(4 \* previous\)\) % 16",s)[1],0)
for k in range(256):
    if (rot>>(4*k))%16 != ((k&-k).bit_length()-1 if k else 0):
        raise ValueError("wrong membership rotation")
counts=dict(positive=0,opposite=0,loops_saved=0,nonunique=0)
def resolve(a,b):
    mask=a[0]&b[1]
    if mask:
        counts["positive"]+=1
    else:
        counts["opposite"]+=1
        a,b=b,a
        mask=a[0]&b[1]
    i=pivot(mask)
    if mask != 1<<i:
        counts["nonunique"]+=1
        raise ValueError("nonunit or wrong modular pivot")
    counts["loops_saved"]+=mask.bit_length()
    bit=1<<i
    return (a[0]^bit)|b[0], a[1]|(b[1]^bit)
pure_replay.resolve=resolve
result=verify(args.source,args.cnf,args.trace,args.checker,args.decoder)
print(json.dumps(result | dict(every_modular_coordinate_verified=True,all_256_rotation_entries_verified=True,
                                actual_source_and_block_audit_plus_tiny_controls=counts),indent=2))
