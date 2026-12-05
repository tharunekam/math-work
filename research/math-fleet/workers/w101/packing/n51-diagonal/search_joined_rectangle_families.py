"""Replay signed donors, regenerate new source families, and test consecutive prefixes."""
from collections import Counter
from hashlib import sha256
from math import isqrt
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import gzip
import json
import os
import sys
import time
from urllib.request import Request,urlopen
from replay_nonsquare_rectangle import check

SRC=Path(__file__).resolve().parent
OUT=Path(sys.argv[1]).resolve();OUT.mkdir(parents=True,exist_ok=True)
CHECKSUMS={17:"6b09d6f1d6d1ff0fa2fa449cdfe08da8c0c06e4b36728d83ad234c0d10598f91",
           18:"8b75877dfe627abf20c2c179083aa3e2b34783dddf6d7c6aa005984eafb83e25",
           19:"ec26ef6e34236ea272e4be6f2155b304449364304ff7654aa48cf05ba2b7dd5d"}
def source(family,n):
    filename=f"o{n}spsr.bkp.zip" if family=="spsr" else f"o{n}sisrs.bkp.zip"
    url=f"https://www.squaring.net/sq/sr/{family}/{filename}"
    path=Path(f"{family}{n}.zip")
    for attempt in range(5):
        try:
            hosturl=url if attempt%2==0 else url.replace("www.","")
            with urlopen(Request(hosturl,headers={"User-Agent":"W101 formal-math archive replay"}),timeout=65) as response:
                data=response.read()
            digest=sha256(data).hexdigest()
            if family=="spsr":assert digest==CHECKSUMS[n]
            path.write_bytes(data)
            print("SOURCE",family,n,url,digest,flush=True);return path
        except Exception:
            if attempt==4:raise
            time.sleep(2*(attempt+1))
def decode(data):
    mask=shift=delta=0
    for c in data:
        delta|=(c&127)<<shift
        if c&128:shift+=7
        else:
            assert delta
            mask+=delta;yield mask
            shift=delta=0
    assert not shift
def encode(masks,path):
    prev=0;raw=bytearray()
    for m in sorted(masks):
        d=m-prev;prev=m
        while d>=128:raw.append((d&127)|128);d>>=7
        raw.append(d)
    Path(path).write_bytes(raw)
def save(name,record):
    (OUT/name).write_text(json.dumps(record,indent=1)+"\n")
def native(name,src):
    run(["c++","-std=c++20","-O3",str(SRC/src),"-o",name],check=True)
def execute(args,name):
    print("RUN",args,flush=True)
    with (OUT/name).open("w") as f:run(args,stdout=f,check=True)
def generate(family,n,cap,pool):
    path=source(family,n);stream=Path(f"{family}{n}.jsonl")
    with (OUT/f"{family}{n}-generate.log").open("w") as out:
        run([sys.executable,str(SRC/"nonsquare_rectangle_lifts.py"),str(path),str(stream),"--cap",str(cap)],stdout=out,check=True)
    old=len(pool); signatures=bytearray();wide=(n+1+32+7)//8
    for line in stream.open():
        m,s,i,a,pts=json.loads(line);pool.add(int(m,16))
        signs=sum((w<h)<<j for j,(_,x,y,w,h) in enumerate(pts))
        packed=(i<<(n+1))|(a<<n)|signs
        signatures+=packed.to_bytes(wide,"little")
    count=len(signatures)//wide
    signature=Path(f"{family}{n}.bin");signature.write_bytes(signatures)
    archive=OUT/f"{family}{n}-signatures.bin.gz"
    with gzip.GzipFile(filename=str(archive),mode="wb",mtime=0,compresslevel=5) as target:target.write(signatures)
    receipt=check(path,signature,n)
    receipt.update(uniqueNew=len(pool)-old,cumulative=len(pool),cap=cap,sourceFamily=family)
    assert receipt["records"]==count;save(f"{family}{n}-replay.json",receipt)
    print("POSITIVE",family,n,count,"new",len(pool)-old,"union",len(pool),flush=True)
    stream.unlink();return count
def exact_geo(cases):
    by_key={}
    for mode,path in cases:
        for line in (OUT/path).read_text().splitlines():
            fields=line.split()
            if mode=="pair":
                n,m,s,c,a,b,_=fields;known=[a]+([b] if b!="0" else [])
            else:
                n,m,s,c,*known=fields
            key=(int(n),m)
            by_key.setdefault(key,(int(c),int(s),known))
    tested=Counter(); start=time.monotonic()
    with (OUT/"fixed-geometry.jsonl").open("w") as results:
        for (n,m),(c,s,known) in sorted(by_key.items(),key=lambda kv:(kv[1][0],kv[0])):
            if c>26 or time.monotonic()-start>900:break
            labels=[k for k in reversed(range(1,n+1)) if int(m,16)>>(k-1)&1]
            assert len(labels)==c and sum(k*(k+1) for k in labels)==s*s
            limit=6000000 if c<=20 else 250000
            inp=f"{s} {c} {limit} "+" ".join(f"{k} {k+1}" for k in labels)+"\n"
            z=run(["./axis","--compact"],input=inp,text=True,capture_output=True,check=True)
            fields=z.stdout.strip().split();status=fields[0];tested[status]+=1
            rec=dict(n=n,mask=m,side=s,labels=labels,known=known,stdout=z.stdout,status=status,limit=limit)
            if status=="witness":
                xy=list(map(int,fields[4:4+2*c]));wh=list(map(int,fields[4+2*c:4+4*c]))
                placements=[[k,*xy[2*i:2*i+2],*wh[2*i:2*i+2]] for i,k in enumerate(labels)]
                cells=set()
                for k,x,y,w,h in placements:
                    assert (w,h) in ((k,k+1),(k+1,k)) and x>=0 and y>=0 and x+w<=s and y+h<=s
                    for dx in range(w):
                        for dy in range(h):
                            cell=(x+dx,y+dy);assert cell not in cells;cells.add(cell)
                assert len(cells)==s*s
                rec["placements"]=placements;save("full-prefix-witness.json",rec)
                print("GEOMETRIC PREFIX WITNESS",n,m,known,flush=True)
            print(json.dumps(rec,separators=(",",":")),file=results,flush=True)
            if status=="witness":break
    save("geometry-summary.json",dict(total=len(by_key),tested=tested,seconds=time.monotonic()-start))
with TemporaryDirectory() as work:
    os.chdir(work)
    pool=set(decode((SRC/"square-inventories-661564.delta").read_bytes()));assert len(pool)==661564
    rect17=source("spsr",17)
    a=check(rect17,SRC/"order17-rectangle-signatures.bin",17,catalog="rect17-masks.txt")
    assert a["records"]==89281;save("spsr17-replay.json",a)
    for line in Path("rect17-masks.txt").open():pool.add(int(line.split()[1],16))
    assert len(pool)==750821;encode(pool,"base17.delta")
    b=check(rect17,SRC/"order17-oblong-signatures.bin",17,gap=1,catalog="donor17.txt")
    assert b["records"]==4504;save("spsr17-donors-replay.json",b)
    native("close","bounded_donor_substitutions.cpp")
    execute(["./close","base17.delta","donor17.txt","66"],"extra-substitutions.txt")
    assert len((OUT/"extra-substitutions.txt").read_text().splitlines())==52
    assert generate("spsr",18,126,pool)==259081
    for n in (13,14,15,16):generate("sisr",n,126,pool)
    for line in (OUT/"extra-substitutions.txt").read_text().splitlines():pool.add(int(line.split()[0],16))
    assert len(pool)==1013598
    for n in (17,18):generate("sisr",n,126,pool)
    encode(pool,"combined.delta");size=len(pool);pool.clear()
    with gzip.open(OUT/"combined.delta.gz","wb",compresslevel=3) as f:f.write(Path("combined.delta").read_bytes())
    save("combined.json",dict(count=size,baseline=661564,bytes=Path("combined.delta").stat().st_size,
                              sha256=sha256(Path("combined.delta").read_bytes()).hexdigest()))
    native("cover","catalogue_prefix_cover.cpp");native("near","fresh_square_complements.cpp")
    native("multi","multi_donor_complements.cpp");native("axis","axis_sweep.cpp")
    execute(["./cover","combined.delta","39","126"],"prefix-cover.log")
    winners=[s for s in (OUT/"prefix-cover.log").read_text().splitlines() if "WITNESS" in s]
    if winners:print("CATALOGUE PREFIX WITNESS",winners,flush=True)
    else:
        execute(["./near","base17.delta","combined.delta","39","90","26"],"one-two-donors.txt")
        execute(["./multi","combined.delta","82","24","7","3"],"three-plus-donors.txt")
        exact_geo([("pair","one-two-donors.txt"),("many","three-plus-donors.txt")])
