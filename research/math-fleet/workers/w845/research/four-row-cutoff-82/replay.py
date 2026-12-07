"""Verify the cutoff-82 prefix search, using a FIFO for the initial catalog."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import json
import os
import subprocess
import tempfile


ROOT=Path(__file__).resolve().parent
DONOR=ROOT/"donor-5.txt"


def compile_program(work,name,flags=()):
    exe=work/name
    subprocess.run(["g++","-O1","-g0","-std=c++17",*flags,str(ROOT/(name+".cc")),"-o",str(exe)],check=True)
    return str(exe)


def convolution(words,H):
    a=[1]+[0]*H
    for w,s in enumerate(words,1):
        old=a[:]
        for j,v in enumerate(s,1):
            for n in range(w*j,H+1):
                a[n]+=(1 if v=="+" else -1)*old[n-w*j]
    return a


def tag(raw):
    return b"/".join(s[:54//w] for w,s in enumerate(raw,1))


def run(work):
    early=compile_program(work,"early",["-DW845_H=82"])
    filtr=compile_program(work,"native-filter")
    tail=compile_program(work,"native-tail")
    fifo=work/"prefix-stream";os.mkfifo(fifo)
    records=defaultdict(set);mult=0
    with (work/"prefix.log").open("wb") as summary:
        process=subprocess.Popen([early,str(DONOR),"4","10000000","1","511","1","0","0",str(fifo),"0","1","0"],stdout=summary)
        with fifo.open("rb") as src:
            for line in src:
                parts=line.strip().split();raw=parts[1:]
                assert len(raw)==9 and all(len(s)==82//w for w,s in enumerate(raw,1))
                records[tag(raw)].add(line.strip());mult+=1
        assert process.wait()==0
    census=(work/"prefix.log").read_text().splitlines()
    assert len(census)==126 and all(row.split()[3]=="closed" for row in census)
    num=sum(map(len,records.values()))
    assert (mult,num,len(records))==(195439,177154,635)
    survivors=work/"survivors.txt";rawhash=sha256()
    with survivors.open("wb") as remaining,(work/"filter.log").open("wb") as log:
        process=subprocess.Popen([filtr],stdin=subprocess.PIPE,stdout=remaining,stderr=log)
        for t in sorted(records):
            for row in sorted(records[t]):
                msg=t+b"\t"+row+b"\n";process.stdin.write(msg);rawhash.update(msg)
        process.stdin.close();assert process.wait()==0
    records.clear()
    report=(work/"filter.log").read_text().splitlines()[-1].split()
    assert report[:2]==["complete",str(num)] and report[-1]=="635"
    n_open=int(report[2])
    pending=work/"pending.txt"
    with survivors.open("rb") as candidates:
        r=subprocess.run([tail,"1000000",str(pending)],stdin=candidates,capture_output=True,check=True)
    if r.stdout:raise AssertionError("candidate found: "+r.stdout.decode())
    final=r.stderr.decode().splitlines()[-1].split()
    assert final[:4]==["complete",str(n_open),str(n_open),"0"] and not pending.read_bytes()
    donor=[s.encode() for s in DONOR.read_text().split()]
    prefix=[s[:82//w] for w,s in enumerate(donor,1)]
    planted=tag(prefix)+b"\t0 "+b" ".join(prefix)+b"\n"
    good=subprocess.run([tail,"1000000",str(pending),"4"],input=planted,capture_output=True,check=True)
    ans=good.stdout.decode().split();assert len(ans)==10 and ans[0]=="HIT"
    words=ans[1:];assert all(w.encode().startswith(s) for w,s in zip(words,prefix))
    p=convolution(words,137);assert max(map(abs,p[:137]))==1 and abs(p[137]+4)<=1
    return dict(prefix_records=mult,distinct_prefixes=num,kernels=635,
                grouped_input_sha256=rawhash.hexdigest(),initial_survivors=n_open,
                exact_tail_nodes=int(final[-1]),capped_prefixes=0,flat137=0,
                positive_regression_coefficient_137=p[137])


if __name__=="__main__":
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as tmp:
        print(json.dumps(run(Path(tmp)),sort_keys=True))
