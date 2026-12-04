"""Stream the linked High trace archives and verify every tree invariant."""
from array import array
from collections import Counter
import hashlib
import io
import json
from pathlib import Path
import tarfile
import time
from durable_sharp_v9_residue import varint_bytes

BASE=Path(__file__).resolve().parent
DATA=BASE/"production_v9"
PREFIX=BASE/"v9_high_100000.tar.gz"


def sha_file(p):
    h=hashlib.sha256()
    with p.open("rb") as stream:
        for chunk in iter(lambda:stream.read(1<<20),b""):
            h.update(chunk)
    return h.hexdigest()


class BigWords:
    def __init__(self,n):
        self.values=array("Q",[0])*n
        self.extra={}
    def __setitem__(self,i,v):
        if v<2**64:
            self.values[i]=v
        else:
            self.extra[i]=v
    def __getitem__(self,i):
        return self.extra.get(i,self.values[i])


class Trace:
    def __init__(self):
        self.cp=json.loads((DATA/"high/checkpoint.json").read_text())
        assert self.cp["status"]=="COMPLETE_UNVERIFIED" and self.cp["frames"]==[]
        n=self.cp["entered_nodes"]
        assert self.cp["closed_nodes"]==n==self.cp["next_id"]==889140
        self.n=n
        self.parent=array("i",[-2])*n
        self.incoming=BigWords(n)
        self.upper=BigWords(n)
        self.count=array("I",[0])*n
        self.height=array("B",[0])*n
        self.size=array("I",[0])*n
        self.degree=array("H",[0])*n
        self.labels=Counter()
        self.sources=[]
        self.boundaries={}
        self.closed=0
        self.chunks=0
        self.zero=0
        self.max_U=0
        self.old_bits=0

    def row(self,r):
        i=r["id"]; par=r["parent"]; p=r["incoming_prime"]; N=r["N"]; U=r["U"]
        assert 0<=i<self.n and self.parent[i]==-2
        self.parent[i]=-1 if par is None else par
        assert self.parent[i]<i
        assert (i==0 and p is None and N==3) or (i>0 and p>=5 and N==p+1)
        self.incoming[i]=p or 0; self.upper[i]=U
        assert N<=U and r["V"]==16*U
        assert U-N==r["cutoff_mantissa"]<<r["cutoff_exponent"] and r["cutoff_mantissa"]<256
        self.max_U=max(self.max_U,U.bit_length()); self.zero+=N==U
        self.old_bits+=1 if N==U else 15
        kids=r["children"]; self.degree[i]=len(kids); self.labels[len(kids)]+=1
        prev=N-1; nxt=i+1; height=1
        packed=varint_bytes(len(kids)+1)+varint_bytes(U-N)
        for lab,k in kids:
            assert prev<lab<U and k==nxt and self.parent[k]==i and self.incoming[k]==lab
            assert self.count[k]>0
            packed+=varint_bytes(lab-prev-1)+self.size[k]
            height=max(height,1+self.height[k]); nxt+=self.count[k]; prev=lab
        assert r["subtree_nodes"]==nxt-i and r["height"]==height and r["packed_bytes"]==packed
        self.count[i]=nxt-i;self.height[i]=height;self.size[i]=packed
        self.closed+=1

    def load(self):
        start=time.monotonic()
        deltas=sorted([(json.loads(p.read_text()),p) for p in (DATA/"deltas").glob("delta_*.json")],
                       key=lambda pair:pair[0]["before_entered"])
        parts=[(PREFIX,None,None)]+[(p.parent/d["archived"],d,p) for d,p in deltas]
        entered=0; trace="0"*64
        for archive,d,receipt in parts:
            digest=sha_file(archive)
            if d is not None:
                assert d["before_entered"]==entered and d["previous_trace"]==trace and digest==d["sha256"]
            else:
                assert digest=="0e97482fa69d9e7b4c84d983eff597f198e5b01773441b9a6f0600c7b163097a"
            cp=None; before=self.closed; first=self.chunks
            with tarfile.open(archive,"r:gz") as tf:
                for member in tf:
                    if member.name.endswith("checkpoint.json"):
                        buf=tf.extractfile(member).read()
                        cp=json.loads(buf)
                        if d is not None: assert hashlib.sha256(buf).hexdigest()==d["state_sha256"]
                    if "/sealed" not in member.name or not member.name.endswith(".jsonl"):
                        continue
                    ch=self.cp["sealed_chunks"][self.chunks]
                    assert member.name.split("/")[-1]==ch["file"]
                    buf=tf.extractfile(member).read()
                    assert len(buf)==ch["bytes"] and hashlib.sha256(buf).hexdigest()==ch["sha256"]
                    count=0
                    for line in io.BytesIO(buf): self.row(json.loads(line));count+=1
                    assert count==ch["node_count"]; self.chunks+=1
            assert cp is not None and cp["closed_nodes"]==self.closed
            if d is not None:assert self.closed-before==d["delta_closed"]
            assert self.chunks==len(cp["sealed_chunks"])
            entered=cp["entered_nodes"]; trace=cp["trace_chain"]; self.boundaries[entered]=trace
            self.sources.append({"archive":str(archive.relative_to(BASE)),"sha256":digest,
                "bytes":archive.stat().st_size,"first_chunk":first,"chunk_count":self.chunks-first,
                "first_closed_offset":before,"closed_count":self.closed-before,"entered":entered,
                "receipt":str(receipt.relative_to(BASE)) if receipt else "v9_100000.manifest.json",
                "receipt_sha256":sha_file(receipt or BASE/"v9_100000.manifest.json")})
        assert self.closed==self.n and self.chunks==len(self.cp["sealed_chunks"])
        assert self.count[0]==self.n and self.height[0]==51 and self.size[0]==self.cp["root_result"]["packed_bytes"]
        assert self.degree[0]==2 and self.incoming[1]==5 and self.incoming[1+self.count[1]]==7
        self.load_sec=time.monotonic()-start

    def preorder(self):
        stack=[]
        for i in range(self.n):
            while stack and i>=stack[-1]+self.count[stack[-1]]:stack.pop()
            assert self.parent[i]==(stack[-1] if stack else -1)
            stack.append(i)
            X=[self.incoming[j] for j in reversed(stack[1:])]+[23,137,547]
            N=3 if i==0 else self.incoming[i]+1
            yield i,X,N,self.upper[i]


def main():
    t=Trace(); t.load()
    start=time.monotonic(); h=bytes(32)
    for i,X,N,U in t.preorder():
        h=hashlib.sha256(h+json.dumps([X,N,U,16*U],separators=(",",":")).encode()).digest()
        if i+1 in t.boundaries:assert h.hex()==t.boundaries[i+1]
    assert h.hex()==t.cp["trace_chain"]
    result={"scope":"Complete frozen numerical High tree, structural and trace-chain verification",
            "lean_root_verified":False,"shape_verified":True,"all_preorder_trace_boundaries_verified":True,
            "configuration":t.cp["config"],"sources":t.sources,"nodes":t.n,"height":t.height[0],
            "root_children":[{"prime":t.incoming[i],"id":i,"nodes":t.count[i]} for i in [1,1+t.count[1]]],
            "chunks":t.chunks,"archives":len(t.sources),"archive_bytes":sum(s["bytes"] for s in t.sources),
            "trace_sha256":h.hex(),"max_cutoff_bits":t.max_U,"zero_delta":t.zero,
            "fixed_field_bits":t.old_bits,"degree_histogram":dict(sorted(t.labels.items())),
            "explicit_varint_bytes":t.size[0],"trace_loader_seconds":t.load_sec,
            "preorder_hash_seconds":time.monotonic()-start,"audit_source_sha256":sha_file(Path(__file__))}
    out=BASE/"complete_high_tree.manifest.json"
    assert not out.exists();out.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:result[k] for k in ("nodes","height","root_children","chunks","archives",
          "archive_bytes","trace_sha256","trace_loader_seconds","preorder_hash_seconds")},indent=2))


if __name__=="__main__":
    main()
