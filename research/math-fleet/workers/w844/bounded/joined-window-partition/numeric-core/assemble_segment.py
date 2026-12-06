"""Replace the single exact row by a proof through sixteen bounded prime groups."""
from pathlib import Path
import argparse, json, hashlib, sys, subprocess
parser=argparse.ArgumentParser()
parser.add_argument("parent",type=Path)
parser.add_argument("destination",type=Path)
args=parser.parse_args()
p=Path(__file__).resolve().parent
original=args.parent.read_text()
src_hash=hashlib.sha256(args.parent.read_bytes()).hexdigest()
assert src_hash=="a251a06980371ab95ca70585aadbe13f65792eb3d04ce86015f1d8c705837d1c"
def body(file,ns):
 data=(p/file).read_text()
 assert data.count("namespace "+ns+"\n")==1
 return data[data.index("namespace "+ns+"\n"):data.index("end "+ns+"\n")+len("end "+ns+"\n")]
location="section\nnamespace W844Interval4_1"
assert original.count(location)==1
block=body("JoinedSegmentSplit.lean","W844MiddleSlice4_1.SegmentSplit")
cells=body("JoinedTwoSegmentCertificate.lean","W844MiddleSlice4_1.RowCertificate")
out=original.replace(location,block+"\n"+cells+"\n"+location)
start="⟨by\n  rw [← W844MiddleSlice4_1.Joined.run_eq 32768 2 983040]"
assert out.count(start)==1
a=out.index(start);b=out.index("⟩",a)+1
out=out[:a]+"⟨(W844MiddleSlice4_1.Joined.run_eq 32768 2 983040).symm.trans\n    W844MiddleSlice4_1.RowCertificate.registered_total⟩"+out[b:]
args.destination.parent.mkdir(parents=True,exist_ok=True)
args.destination.write_text(out)
print(len(out.encode()),hashlib.sha256(out.encode()).hexdigest())
