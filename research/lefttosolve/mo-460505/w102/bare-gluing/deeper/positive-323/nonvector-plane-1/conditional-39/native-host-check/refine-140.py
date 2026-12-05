"""Refine the exhausted 3,000,000-node D(1334)=140 search on its three registered native hosts."""
import base64
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import zlib

ROOT=Path("research/lefttosolve/mo-460505/w102")
STUDY=ROOT/"bare-gluing/deeper/positive-323"
CASES=STUDY/"nonvector-plane-1/conditional-39"
SHORT=STUDY/"short-domain"
HOSTS=STUDY/"template-bank/joint-independent/global-cap/native-1334-seven.json"

def load(path):
    return json.loads(path.read_bytes())
def save(path,value):
    path.write_text(json.dumps(value,sort_keys=True,separators=(",",":"))+"\n")
def digest(raw):
    return hashlib.sha256(raw).hexdigest()
def run(*args):
    subprocess.run([str(a)for a in args],check=True)

def prepare(w):
    w.mkdir(parents=True,exist_ok=True)
    prior=CASES/"hosted/first-pass/sum-140.json"
    old=load(prior)
    assert old["signed_sum"]==140 and old["status"]=="NODE_LIMIT" and old["node_limit"]==3000000
    assert subprocess.check_output(["git","hash-object",str(prior)],text=True).strip()=="7abd0ff7405f3703e99c2d1683580aa9d33e1f45"
    run("node",STUDY/"global-vector-hosts/export-inputs.mjs",w/"catalogue")
    bits=bytearray((w/"catalogue/forbidden.bin").read_bytes())
    assert digest(bits)=="233fef2dcfd2c63c433b2076ea4918046c60863fe714756c42f0507f85f89b51"
    for path in (STUDY/"global-vector-hosts/all-hosts-forbidden-sums.json",SHORT/"universal-shared-pair-forbidden-sums.json"):
        pack=load(path);patch=zlib.decompress(base64.b64decode(pack["bitmask_zlib_base64"],validate=True))
        assert digest(patch)==pack["bitmask_sha256"] and len(patch)==len(bits)
        bits=bytearray(a|b for a,b in zip(bits,patch))
    for s,axes in [(997,(393,928,1354)),(1297,(393,961,1021))]:
        for d in axes:
            k=2187*d+s;bits[k//8]|=1<<(k%8)
    assert digest(bits)=="76e192814f7531280ebd228d747f337f0243847c3cb3023fd35cbeaebeb73c8b"
    (w/"search-mask.bin").write_bytes(bits)
    save(w/"search-mask.json",{"bitmask_sha256":digest(bits),"bitmask_zlib_base64":base64.b64encode(zlib.compress(bits,9)).decode()})
    archive=load(SHORT/"nonvector-fragments.json");raw=zlib.decompress(base64.b64decode(archive["data"]))
    assert digest(raw)=="ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad"
    (w/"fragments.json").write_bytes(raw)
    save(w/"exterior.json",[224,707,806,1015,1022,1508,1579])
    run("python",CASES/"prepare-signed-39.py",CASES,SHORT,SHORT/"conditional-forbidden-sums.json",w)
    run("g++","-O3","-std=c++17",CASES/"witness-39-bitset.cpp","-o",w/"solver")

def classify(w,idx,out):
    g=next(g for g in load(HOSTS)["groups"]if g["signed_sum"]==140)
    assert sorted(m["signed_id"]for m in g["rows"])==[1449,1450,2817]
    m=next(m for m in g["rows"] if m["signed_id"]==idx)
    loc=w/str(idx);loc.mkdir(exist_ok=True)
    save(loc/"root.json",{"dir":1334,"opts":[140],"native_model":m})
    run("node",CASES/"physical-signed-39.mjs",SHORT/"stabilized-hulls.mjs",SHORT/"direct-census.json",
        SHORT/"translated-census.json",w/"fragments.json",CASES/"signed-input-39.json",loc,loc/"root.json",w/"exterior.json",w/"search-mask.json")
    physical=loc/"signed-140.json"
    run("python",CASES/"verify-signed-hulls.py","--geometry",ROOT/"bare-gluing/deeper","--canonical",ROOT/"constructions",
        "--fragments",w/"fragments.json","--initial",CASES/"signed-input-39.json","--physical",physical,
        "--mask",w/"search-mask.json","--native-models",HOSTS,"--output",loc/"replay.json")
    replay=load(loc/"replay.json");status="EXCLUDED";row=None
    if replay["base_obstruction"] is None:
        run("python",CASES/"make-conditional-data.py",w/"data.txt",physical,loc/"conditional.txt")
        groups=[list(map(int,r.split()))for r in (loc/"conditional.txt").read_text().splitlines()]
        assert len(groups)==6 and all(line[0]==len(line)-1 for line in groups)
        D=dict(zip(groups[3][1::2],groups[3][2::2]))
        for d,s in m["signed_native_table"]:assert D.setdefault(d,s)==s
        signed=[v for p in sorted(D.items())for v in p];groups[3]=[len(signed),*signed]
        (loc/"conditional.txt").write_text("".join(" ".join(map(str,r))+"\n" for r in groups))
        run(w/"solver",loc/"conditional.txt",w/"search-mask.bin",15000000,1,1,loc/"result.tsv",140,141)
        row=(loc/"result.tsv").read_text().split();assert row[0]=="140"
        status={"STATIC":"EXCLUDED","EXCLUDED":"EXCLUDED","UNRESOLVED":"NODE_LIMIT","POSITIVE":"CANDIDATE"}[row[1]]
        if status=="CANDIDATE":assert row[42]=="S" and len(set(map(int,row[15:42])))==27
    raw=physical.read_bytes()
    save(out,{"sample":323,"plane":1,"required_point":39,"signed_sum":140,"native_id":idx,"node_limit":15000000,
              "status":status,"checked_physical":replay,"signed_search":row,"physical_sha256":digest(raw),
              "physical_zlib_base64":base64.b64encode(zlib.compress(raw,9)).decode(),
              "base":subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip(),"ambient_solution":False})
    print(idx,status,replay["remaining_optional"],flush=True)

if __name__=="__main__":
    work=Path(sys.argv[1]).resolve()
    if len(sys.argv)==2:prepare(work)
    else:classify(work,int(sys.argv[2]),Path(sys.argv[3]))
