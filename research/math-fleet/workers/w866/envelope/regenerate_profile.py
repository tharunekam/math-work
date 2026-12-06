"""Rebuild the mixed four/five-mark table in a fresh directory."""
import argparse,csv,json,shutil,subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

parser=argparse.ArgumentParser()
parser.add_argument("phases",type=Path)
parser.add_argument("prime_search",type=Path)
parser.add_argument("output",type=Path)
opt=parser.parse_args()
root=Path(__file__).resolve().parent
orders=(101,103,107,109,113,121,125,127,128,131,137,139,149,151,157,163,167,169,173,179,181,191,193,197,199,211,223,227,229,233,239,241,243,251,256,257,263,269,271,277,281,283,289,293,307,311,313,317,331,337,343,347,349,353,359,361,367,373,379,383,389,397,521,523,529,541,547,557,563,569,571,577,587,593,599)
with TemporaryDirectory() as tmp:
    work=Path(tmp)
    for n in ("singer.py","ruzsa.py","make_profile.py","gain4.csv"):
        shutil.copyfile(root/n,work/n)
    for source,name in ((opt.prime_search,"prime"),(root/"crop.cpp","crop")):
        subprocess.run(["c++","-std=c++17","-O3","-Wall","-Wextra","-Werror",source,"-o",work/name],check=True)
    prime=subprocess.run([work/"prime",opt.phases,"100","1029","5","15000",work/"prime5.csv"])
    assert prime.returncode==1
    with (work/"prime5.csv").open() as f:
        have={int(r["m"]) for r in csv.DictReader(f)}
    missing=sorted(set(range(100,1030))-have)
    assert len(missing)==30
    (work/"targets").write_text("".join(f"{m} 5\n" for m in missing))
    subprocess.run(["python3",work/"singer.py",opt.phases,",".join(map(str,orders)),work/"singer-more.json"],check=True)
    with (work/"bases").open("w") as f:
        for r in json.loads((work/"singer-more.json").read_text()).values():
            print("Singer",r["q"],r["modulus"],len(r["marks"]),*r["marks"],file=f)
    remaining=subprocess.run([work/"crop",work/"bases",work/"targets",work/"extra5.csv"])
    assert remaining.returncode==1
    with (work/"extra5.csv").open() as f:
        extra={int(r["m"]) for r in csv.DictReader(f)}
    expected={115,116,141,201,213}
    assert set(missing)-extra==expected
    (work/"final-five.csv").write_text("gain,m,family,q,d,start,width\n")
    subprocess.run(["python3",work/"make_profile.py"],check=True)
    for n in ("rulers.csv","profile-cubics.csv","modular-bases.json"):
        assert (work/n).read_bytes()==(root/n).read_bytes(),n
    shutil.copyfile(work/"rulers.csv",opt.output)
