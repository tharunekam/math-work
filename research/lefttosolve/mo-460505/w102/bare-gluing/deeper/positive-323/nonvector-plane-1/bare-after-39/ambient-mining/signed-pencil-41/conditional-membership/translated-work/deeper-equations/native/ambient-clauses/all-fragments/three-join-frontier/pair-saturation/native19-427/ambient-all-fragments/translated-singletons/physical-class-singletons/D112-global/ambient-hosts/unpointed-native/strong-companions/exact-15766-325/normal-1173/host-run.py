"""Run the four disjoint hosts of the 1173 stratum in physical-root order."""
import concurrent.futures
import json
import subprocess
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
source=here.parents[1];inputs=[here.parents[2]/"restored-native-pilot/full-unpointed.txt",source/"native-new-short/constraints.txt",source/"native-new-short/signed-families.txt"]
coords=json.loads((here/"signed-coordinates.json").read_text())
def work(mark):
    dest=here/str(mark)
    while True:
        states=sorted(dest.glob("status-*.json"),key=lambda p:int(p.stem.split("-")[1])) if dest.is_dir() else []
        if states and json.loads(states[-1].read_text())["complete"]:break
        with (here/(str(mark)+"-worker.log")).open("a") as out:
            subprocess.run([sys.executable,here/"advance.py",str(mark),"--new-nodes","6000000","--budget","75000"],stdout=out,check=True)
    with (here/(str(mark)+"-verify.log")).open("a") as out:
        subprocess.run([sys.executable,here/"verify-and-package.py",str(mark),here.parent/"verified-15766/check-cover",*inputs],stdout=out,check=True)
    c=json.loads((dest/"proof.json").read_text())
    print(mark,c["size"],c["direct_cpp_replay"]["empty_groups"],c["raw_sha256"],flush=True)
if __name__=="__main__":
    host=int(sys.argv[1]);threads=int(sys.argv[2])
    ids=sorted(int(i) for i,r in coords.items() if r["host"]==host)
    assert host in (112844,111334,1205,1208) and ids
    with concurrent.futures.ThreadPoolExecutor(max_workers=threads) as pool:list(pool.map(work,ids))

