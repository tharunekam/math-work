"""Stream the original dense width-45 masks into an independent parity-fiber verifier."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

KNOWN={21:8281508,22:265779,23:2892,24:2,25:0}


def run(k,enumerator,checker,output):
    start=time.monotonic()
    previous=json.loads(output.read_text()) if output.is_file() else []
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        fifo=Path(tmp)/"patterns";os.mkfifo(fifo)
        left=subprocess.Popen([str(enumerator),str(fifo),str(k)],stdout=subprocess.PIPE)
        right=subprocess.Popen([str(checker),str(41-k),"--summary"],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        digest=hashlib.sha256()
        try:
            with fifo.open("rb") as source:
                for chunk in iter(lambda:source.read(65536),b""):
                    digest.update(chunk)
                    right.stdin.write(chunk)
            right.stdin.close()
            stream=right.stdout.read().splitlines()
            assert right.wait()==0
            enumerated=json.loads(left.stdout.read())
            assert left.wait()==0
        finally:
            for child in (left,right):
                if child.poll() is None:child.kill();child.wait()
    if len(stream)!=1:raise RuntimeError("A putative 41-point counterexample was emitted: "+str(stream[:2]))
    count,extensions,nodes,largest=map(int,stream[0].split())
    assert enumerated["patterns"]==count==KNOWN[k] and extensions==0
    result={"fixed_even_population":k,"first_forbidden_odd_population":41-k,
            "fiber_count":count,"forbidden_extensions":extensions,"enumerator":enumerated,
            "clique_nodes":nodes,"largest_fiber_search":largest,"decimal_stream_sha256":digest.hexdigest(),
            "elapsed_seconds":round(time.monotonic()-start,3)}
    previous=[row for row in previous if row["fixed_even_population"]!=k]+[result]
    temp=output.with_suffix(".json.tmp")
    temp.write_text(json.dumps(sorted(previous,key=lambda r:r["fixed_even_population"]),indent=2)+"\n")
    temp.replace(output)
    print(json.dumps(result),flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("enumerator",type=Path)
    p.add_argument("checker",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("sizes",nargs="+",type=int,choices=list(KNOWN))
    a=p.parse_args()
    for k in a.sizes:run(k,a.enumerator.resolve(),a.checker.resolve(),a.output.resolve())
