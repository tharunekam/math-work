"""Assemble independently checkpointed border blocks and verify the complete canonical trace."""
import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("trace",type=Path)
parser.add_argument("output",type=Path)
args=parser.parse_args()
here=Path(__file__).resolve().parent
source_dir=args.trace.resolve()
output=args.output.resolve()
output.mkdir(exist_ok=True,parents=True)
starts=range(0,1<<22,1<<16)
keys=["words20","revWords","forward","separate","compared","nr"]
totals={key:0 for key in keys}
fingerprint=0
histogram=[0]*29
blocks=[]
reverse=[int(f"{v:011b}"[::-1],2) for v in range(2048)]

with tempfile.TemporaryDirectory(dir=output.parent) as temp:
    workspace=Path(temp)
    with (workspace/"join-order.bin").open("wb") as combined:
        for low in starts:
            prefix=f"{low:07d}"
            item=json.loads((source_dir/(prefix+".json")).read_bytes())
            stats=item["stats"]
            assert stats["low"]==low and stats["high"]==low+(1<<16)
            data=(source_dir/(prefix+".uint64le")).read_bytes()
            assert len(data)==16*stats["nr"]
            assert sha256(data).hexdigest()==stats["canonical_sha256"]
            assert sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==item["git_blob"]
            previous=(-1,-1)
            for left,right in struct.iter_unpack("<QQ",data):
                assert (left,right)>previous
                previous=(left,right)
                high=right>>23
                border=(reverse[high&2047]<<11)|reverse[high>>11]
                assert low<=border<stats["high"]
            combined.write(data)
            for key in keys: totals[key]+=stats[key]
            fingerprint=(fingerprint+int(stats["fp"]))%2**64
            histogram=[a+b for a,b in zip(histogram,stats["bins"],strict=True)]
            blocks.append({"first":low,"end":stats["high"],"pairs":stats["nr"],
                           "sha256":stats["canonical_sha256"],"git_blob":item["git_blob"]})
    assert list(totals.values())==[111180498,43664460,13147146896,2454508604,6827387261,2892294]
    assert fingerprint==18315422863504416149
    commands=[
      ["c++","-std=c++20","-O3","-Wall","-Wextra","-Werror",str(here.parent/"audit.cpp"),"-o","audit"],
      [str(workspace/"audit")],
      [sys.executable,"-I",str(here.parent/"verify.py"),str(workspace)],
      [sys.executable,"-I",str(here/"verify_slices.py"),str(workspace/"opposed-21-20.uint64le")],
    ]
    runs=[]
    for i,cmd in enumerate(commands):
        proc=subprocess.run(cmd,cwd=workspace,capture_output=True,timeout=1800)
        (output/f"command-{i}.stdout").write_bytes(proc.stdout)
        (output/f"command-{i}.stderr").write_bytes(proc.stderr)
        assert proc.returncode==0 and not proc.stderr, (cmd,proc.returncode,proc.stderr[-2000:])
        runs.append({"command":cmd,"exit_status":proc.returncode,"stdout_sha256":sha256(proc.stdout).hexdigest()})
    for name in ("opposed-21-20.uint64le","minimal.tsv","menus.tsv","optimal.tsv","optimization.json"):
        (workspace/name).replace(output/name)
receipt={"blocks":blocks,"counts":totals,"fingerprint_mod_2pow64":str(fingerprint),
         "smallest_step_counts":histogram,"commands":runs,
         "result":json.loads((output/"optimization.json").read_bytes()),"exit_status":0}
(output/"assembly.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt["result"]))
