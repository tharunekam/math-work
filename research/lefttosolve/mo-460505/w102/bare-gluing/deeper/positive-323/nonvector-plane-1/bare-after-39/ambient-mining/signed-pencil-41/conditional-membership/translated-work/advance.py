"""Exhaust one of four disjoint lanes in the frozen 638190 translated-plane census."""
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from urllib.error import HTTPError,URLError
from urllib.parse import quote
from urllib.request import Request,urlopen
import zlib

BASE=Path("research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323")
AREA=BASE/"nonvector-plane-1/bare-after-39/ambient-mining/signed-pencil-41"
MEM=AREA/"conditional-membership"
RUN=MEM/"translated-work"
BRANCH="research/math-fleet/w102"
REPO="tharunekam/math-work"
def digest(raw):return hashlib.sha256(raw).hexdigest()
def doc(path):return json.loads(path.read_text())
def third(a,b):
    return sum((a//(3**i)+b//(3**i))%3*(3**i) for i in range(7))
def remaining():
    q=doc(BASE/"template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/absolute-signed-638190.json")
    mask=zlib.decompress(base64.b64decode(q["bitmask_zlib_base64"],validate=True))
    assert digest(mask)=="2aaa9ad4d98fee222f6250fb2b511d83cf2ce206d494dc3f223b0121503cebd8" and len(mask)==597872
    source=doc(AREA/"first-pencil-marker-certificates.json")["domains"]
    neg=lambda x:third(x,x)
    rep=lambda x:min(x,neg(x))
    def excluded(t):
        return any((mask[(k*2187+t)//8]>>((k*2187+t)%8))&1 for k in {41,rep(third(41,t)),rep(third(41,neg(t)))})
    assert len(source)==len(set(source))==673 and source==sorted(source)
    result=[t for t in source if not excluded(t)]
    assert not set([773,1023,1170,1854,1934])&set(result)
    return result
def api(path,data=None):
    token=os.environ["GH_TOKEN"];url="https://api.github.com/repos/"+REPO+"/contents/"+quote(str(path),safe="/")
    if data is None:url+="?ref="+quote(BRANCH,safe="")
    req=Request(url,data=None if data is None else json.dumps(data).encode(),method="GET" if data is None else "PUT",headers={"Authorization":"Bearer "+token,"Accept":"application/vnd.github+json","User-Agent":"W102-marked-plane-research","X-GitHub-Api-Version":"2022-11-28"})
    with urlopen(req,timeout=45) as f:return json.load(f)
def remote(path):
    for attempt in range(6):
        try:return base64.b64decode(api(path)["content"])
        except HTTPError as e:
            if e.code==404:return None
            if e.code not in {429,500,502,503,504}:raise
        except (TimeoutError,URLError):pass
        time.sleep(min(2**attempt,15))
    raise RuntimeError("could not read the unique checkpoint path")
def check_packet(data,ids):
    assert data["inputs"]==ids and data["specimen"]==323 and data["axis"]==41
    assert [r["assumption"] for r in data["rows"]]==[[41,t] for t in ids]
    assert data["pins"]==[doc(RUN/"request-638190.json")["source_commit"],"638190"]
    for r in data["rows"]:
        if r.get("open"):assert not ({"steps","translated_planes","endpoints"}&r.keys())
        else:assert "steps" in r and ("translated_planes" in r)!=("endpoints" in r)
def verify_rows(work,rows):
    if not rows:return
    packet={"flags_sha256":"6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea","classes_sha256":"ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93","rows":rows}
    proof=work/"positive.json";proof.write_text(json.dumps(packet))
    subprocess.run([sys.executable,str(MEM/"verify-pencil-membership.py"),str(work/"physical-6118.bin"),str(work/"export.groups"),str(work/"native-initial.txt"),str(proof)],check=True)
def main():
    lane=int(sys.argv[1]);work=Path(sys.argv[2]).resolve()
    assert 0<=lane<4 and os.environ["GITHUB_REPOSITORY"]==REPO and os.environ["GITHUB_REF"]=="refs/heads/"+BRANCH
    request=doc(RUN/"request-638190.json")
    assert request["schema"]==1 and request["scope"]=="specimen323-other-D41-values"
    for name,wanted in request["source_sha256"].items():
        assert "/" not in name and digest((MEM/name).read_bytes())==wanted
    ids=remaining()
    assert digest(json.dumps(ids,separators=(',',':')).encode())==request["remaining_sha256"] and len(ids)==request["remaining_count"]
    stride=12; work.mkdir(parents=True,exist_ok=True)
    prepared=False
    for i in range(lane*stride,len(ids),4*stride):
        chosen=ids[i:i+stride];target=RUN/"chunks"/f"{i:03d}-{i+len(chosen):03d}.json"
        old=remote(target)
        if old is not None:
            check_packet(json.loads(old),chosen);print("checked existing",i,flush=True);continue
        if not prepared:
            subprocess.run([sys.executable,str(MEM/"prepare-membership-ledger.py"),".",str(work)],check=True)
            prepared=True
        result=work/"case.json"
        command=[sys.executable,str(MEM/"translate-pencil-planes.py"),str(work/"physical-6118.bin"),str(work/"export.groups"),str(work/"native-initial.txt"),str(result),*map(str,chosen)]
        subprocess.run(command,check=True)
        packet=doc(result)
        packet.update(specimen=323,axis=41,inputs=chosen,pins=[request["source_commit"],"638190"])
        check_packet(packet,chosen)
        verify_rows(work,[r for r in packet["rows"] if not r.get("open")])
        body=(json.dumps(packet,separators=(',',':'))+"\n").encode()
        text=f"mo-460505 classify signed-pencil roots {i+1}-{i+len(chosen)} by conditional plane translations"
        for attempt in range(15):
            try:
                api(target,{"branch":BRANCH,"message":text,"content":base64.b64encode(body).decode()})
            except HTTPError as e:
                if e.code not in {409,422,429,500,502,503,504}:raise
            except (TimeoutError,URLError):pass
            old=remote(target)
            if old is not None:
                assert old==body,"different scientific result at the exact checkpoint"
                break
            time.sleep(min(attempt+1,12))
        else:raise RuntimeError("four-lane worker failed to checkpoint signed results")
        print("durable",i,len(chosen),"excluded",sum(not r.get("open",False) for r in packet["rows"]),flush=True)
if __name__=="__main__":main()
