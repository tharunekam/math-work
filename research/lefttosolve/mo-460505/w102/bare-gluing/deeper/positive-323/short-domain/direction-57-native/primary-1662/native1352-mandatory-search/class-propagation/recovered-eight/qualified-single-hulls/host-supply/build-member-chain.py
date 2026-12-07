"""Build ascending chains for the least-representative physical classes."""
import argparse,hashlib,sys
from array import array
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__);p.add_argument("classes",type=Path);p.add_argument("out",type=Path);a=p.parse_args()
labels=array("i");labels.frombytes(a.classes.read_bytes());assert sys.byteorder=="little" and labels.itemsize==4
n=len(labels);assert n==3481*2187
nxt=array("i",[-1])*n
for v in range(n-1,-1,-1):
    c=labels[v];assert 0<=c<=v and labels[c]==c
    if c!=v:nxt[v]=nxt[c];nxt[c]=v
with a.out.open("wb") as file:nxt.tofile(file)
print(n,hashlib.sha256(a.out.read_bytes()).hexdigest())
