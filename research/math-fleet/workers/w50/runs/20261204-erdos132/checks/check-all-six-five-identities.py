"""Recheck all exact five-colour six-site obstruction identities over the integers."""
from concurrent.futures import ProcessPoolExecutor
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

checker = None
def initialize(path):
    global checker
    spec=importlib.util.spec_from_file_location("primary_gram_checker",path)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    checker=mod.check

def grade(rows):
    hist={}
    for line in rows:
        row=json.loads(line)
        if not checker(row):
            raise ValueError("false polynomial identity")
        d=sum(z[1] for z in row["product"])
        hist[d]=hist.get(d,0)+1
    return hist

def main():
    source=Path(sys.argv[1]); primary=Path(sys.argv[2]); out=Path(sys.argv[3])
    if hashlib.file_digest(source.open("rb"),"sha256").hexdigest()!="64a1448ddc027ed1464551385f9f41b9531724b55dfa5941dcc56625daca9fab":
        raise ValueError("incorrect immutable six-site input")
    def chunks():
        chunk=[]
        with gzip.open(source,"rt") as f:
            for line in f:
                x=re.search(r'"n":6,"pattern":\[([0-9,]+)\]',line[:200])
                if not x:
                    raise RuntimeError("unknown public header")
                if max(map(int,x[1].split(",")))!=4: continue
                chunk.append(line)
                if len(chunk)==256:
                    yield chunk
                    chunk=[]
        if chunk: yield chunk
    from multiprocessing import Pool
    hist={}
    with Pool(max(1,min(4,os.cpu_count() or 1)),initializer=initialize,initargs=(str(primary),)) as pool:
        for d in pool.imap_unordered(grade,chunks(),chunksize=1):
            for k,v in d.items(): hist[k]=hist.get(k,0)+v
    if sum(hist.values())!=116298:
        raise AssertionError(hist)
    out.write_text(json.dumps({"verified":sum(hist.values()),"degrees":hist,"method":"exact sparse integer polynomial expansion, public primary verifier","checker_sha256":hashlib.sha256(primary.read_bytes()).hexdigest()},indent=2)+"\n")
    print(out.read_text(),flush=True)
if __name__=="__main__":
    main()
