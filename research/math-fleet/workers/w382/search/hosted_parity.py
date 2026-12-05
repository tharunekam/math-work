"""Partition the immutable width-45 enumeration, then exclude an odd extension in every part."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
PARTS=8
EXPECTED={21:8281508,22:265779,23:2892,24:2,25:0}

def build(source,output):
    subprocess.run(["g++","-std=c++20","-O3","-DNDEBUG",str(source),"-o",str(output)],check=True)

def save(path,obj):
    path.write_text(json.dumps(obj,indent=2)+"\n")

def partition(prior,out):
    out.mkdir(exist_ok=True,parents=True)
    source=prior/"adaptive/beyond48/extreme45.cpp"
    assert hashlib.sha256(source.read_bytes()).hexdigest()=="a7fa8b00dd2ff5b3815f31d77a2cae443ff8978eb707c4bee099834c1073b9ab"
    exe=(out/"enumerate").resolve()
    build(source,exe)
    all_masks=out/"all21.txt"
    enum={}
    for k,target in [(25,out/"all25.txt"),(21,all_masks)]:
        run=subprocess.run([exe,target,str(k)],check=True,capture_output=True,text=True,timeout=6000)
        enum[k]=json.loads(run.stdout)
        assert enum[k]["patterns"]==EXPECTED[k] and enum[k]["size"]==k and enum[k]["width"]==45
    assert (out/"all25.txt").stat().st_size==0
    counts=[0]*PARTS
    digests=[hashlib.sha256() for _ in range(PARTS)]
    full=hashlib.sha256()
    from contextlib import ExitStack
    with ExitStack() as stack:
        files=[stack.enter_context((out/f"part-{i}.txt").open("wb")) for i in range(PARTS)]
        with all_masks.open("rb") as data:
            for i,line in enumerate(data):
                v=int(line)
                assert 0<=v<2**45 and v.bit_count()==21
                group=i%PARTS
                full.update(line);digests[group].update(line);counts[group]+=1;files[group].write(line)
    assert sum(counts)==EXPECTED[21] and max(counts)-min(counts)<=1
    save(out/"enumeration.json",{"worker":os.environ["GITHUB_SHA"],"enumerator_source":hashlib.sha256(source.read_bytes()).hexdigest(),
        "enumerations":enum,"original_stream_sha256":full.hexdigest(),"parts":[{"i":i,"count":counts[i],"sha256":digests[i].hexdigest()} for i in range(PARTS)]})

def fiber(part,where,out):
    meta=json.loads((where/"enumeration.json").read_bytes());rec=meta["parts"][part]
    path=where/f"part-{part}.txt"
    assert rec["i"]==part and hashlib.sha256(path.read_bytes()).hexdigest()==rec["sha256"]
    out.mkdir(parents=True,exist_ok=True);exe=(out/"clique").resolve()
    src=HERE/"clique_fibers.cpp";build(src,exe)
    with path.open("rb") as data:
        run=subprocess.run([exe,"20","--summary"],stdin=data,capture_output=True,timeout=6500)
    assert run.returncode==0 and not run.stderr and len(run.stdout.splitlines())==1,run.stdout[-900:]
    rows,hits,nodes,largest=map(int,run.stdout.split())
    assert rows==rec["count"] and hits==0
    save(out/f"fiber-{part}.json",{"worker":os.environ["GITHUB_SHA"],"part":part,"count":rows,"extensions":hits,
          "clique_nodes":nodes,"largest_fiber":largest,"input_sha256":rec["sha256"],"checker_sha256":hashlib.sha256(src.read_bytes()).hexdigest(),
          "argv":["clique","20","--summary"],"exit":run.returncode,"stdout":run.stdout.decode()})

def finish(batch,where,out):
    enum=json.loads((batch/"enumeration.json").read_bytes());parts=[json.loads((where/f"fiber-{i}.json").read_bytes()) for i in range(PARTS)]
    old=json.loads((HERE/"parity-sweep-local.json").read_bytes())
    assert {r["fixed_even_population"] for r in old}=={22,23,24}
    for r in old:assert r["fiber_count"]==EXPECTED[r["fixed_even_population"]] and r["forbidden_extensions"]==0
    for i,p in enumerate(parts):
        assert p["worker"]==enum["worker"]==os.environ["GITHUB_SHA"] and p["part"]==i and p["input_sha256"]==enum["parts"][i]["sha256"] and p["extensions"]==0
    assert sum(p["count"] for p in parts)==EXPECTED[21] and enum["enumerations"]["25"]["patterns"]==0
    out.mkdir(parents=True,exist_ok=True)
    save(out/"all-parity-cases.json",{"claim":"No 41-point four-term-progression-free subset of the 90 positions (finite native enumeration)",
        "worker":os.environ["GITHUB_SHA"],"size21":parts,"size25":enum["enumerations"]["25"],"enumeration":enum,"earlier_sweeps":old,"kernel_verified":False})

if __name__=="__main__":
    if sys.argv[1]=="partition": partition(Path(sys.argv[2]),Path(sys.argv[3]))
    elif sys.argv[1]=="fiber":fiber(int(sys.argv[2]),Path(sys.argv[3]),Path(sys.argv[4]))
    elif sys.argv[1]=="finish":finish(*(Path(x) for x in sys.argv[2:]))
