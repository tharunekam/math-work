#!/usr/bin/env python3
"""Reconcile new bare signed clauses against all retained specimen-323 native hosts."""
from array import array
import argparse,base64,collections,hashlib,itertools,json,pathlib,zlib
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
N=2187
@lru_cache(maxsize=14000)
def add(a,b,sign=1):
    out,p=0,1
    for _ in range(7):
        out+=p*((a%3+sign*(b%3))%3);a//=3;b//=3;p*=3
    return out
def rep(x):return min(x,add(0,x,-1))
def arms(d,t):return (d,rep(add(d,t)),rep(add(d,t,-1)))
def canonical(d,t):return N*min(arms(d,t))+t
def add_orbit(bits,d,t):
    for x in arms(d,t):
        n=N*x+t;bits[n//8]|=1<<(n%8)
def bit(bits,k):return bool(bits[k//8]&(1<<(k%8)))
def ck(x,msg):
    if not x:raise ValueError(msg)
def digest(b):return hashlib.sha256(b).hexdigest()
def one_set(obj):return {canonical(*p) for p in obj}
def check_growth(base,C,seed,trace,terminal):
    signs=base.copy();P=set(seed);ck(len(P)==3,"seed")
    for k in C:
        d,t=divmod(k,N)
        for x in arms(d,t):ck(signs.get(x,t)==t,"signed-conflict");signs[x]=t
    for x,y,d,t,z in trace:
        ck(x!=y and x in P and y in P and z not in P,"physical-members")
        ck(d==rep(add(x,y,-1)) and signs.get(d)==t and z==add(t,add(x,y),-1),"physical-ternary")
        P.add(z)
    ck(len(trace)==25 and len(P)==28 and P==set(terminal),"capacity")

class Packed:
    def __init__(self, fmt, width):
        self.buf=array(fmt);self.width=width
    def append(self,x):
        ck(len(x)==self.width,"incorrect packed row")
        self.buf.extend(x)
    def __len__(self):
        return len(self.buf)//self.width
    def __getitem__(self,i):
        if not 0<=i<len(self):raise IndexError(i)
        return frozenset(self.buf[self.width*i:self.width*(i+1)])

def read_data(A):
    bank=json.loads(A.seven.read_text());H=json.loads(A.horn.read_text())
    raw=A.roster.read_bytes();ck(digest(raw)=="b7b6b312739d4c40f1e7e056fb90aa1c580d7533470833aab3c36ba89216ba05","native file")
    f=iter(raw.splitlines());ck(int(next(f))==109,"original count")
    base=dict(tuple(map(int,next(f).split())) for i in range(109));basekeys=one_set(base.items())
    domains=[tuple(list(base)[1+3*i:4+3*i]) for i in range(36)]
    supports=[set(B)|{rep(base[B[0]])} for B in domains]
    bits=bytearray(zlib.decompress(base64.b64decode(bank["global_zlib_base64"])))
    for x in [(143,389),(383,15),(256,1780),(858,512)]:add_orbit(bits,*x)
    ck(digest(bits)=="9b5c787deb4641a8d12132273afa3c8a6d8b96d8935dc1e05d834581b4feadc4","638160 baseline")
    rows=[];profiles=Packed("I",6);axes=Packed("H",13);shorts=Packed("H",4)
    # Each native table has three distinct nonzero totals from its three local orbits.
    by=collections.defaultdict(list)
    ck(int(next(f))==59987,"predecessor count")
    for line in f:
        s,id,*flat=map(int,line.split())
        if (s,id) in {(0,189),(1,1492)}:continue
        ix=len(rows);rows.append((s,id));aa=flat[::2];tt=flat[1::2]
        zero=tuple(d for d,t in zip(aa,tt) if not t);summed={}
        for d,t in zip(aa,tt):
            if t:summed.setdefault(t,[]).append(d)
        ck(len(zero)==4 and len(summed)==3 and all(len(q)==3 for q in summed.values()),"native geometry")
        L=frozenset(({N*d for d in zero}|{N*min(lst)+t for t,lst in summed.items()})-basekeys)
        ck(len(L)==6,"nonoriginal local signs")
        for k in L:by[k].append(ix)
        profiles.append(L);axes.append(frozenset(aa));shorts.append(frozenset(zero))
    ck(len(rows)==59985,"current roster coverage")
    edges=collections.defaultdict(set)
    for k,n,vs in json.loads(zlib.decompress(base64.b64decode(H["groups_zlib_base64"]))):
        ck(len(by[k])==n or len(by[k])<=n,"positive-native multiplicity")
        edges[k].update(vs)
    groups=list(edges)
    for k,vs in bank["signed_edges"]:edges[k].update(vs)
    # Five reversible short equivalences of the physical bare geometry.
    for d,t in [(38,85),(119,1310),(314,1260),(423,460),(870,884)]:edges[d*N].add(t*N);edges[t*N].add(d*N)
    for d,t,v,w in [(13,2147,423,0),(32,482,460,0),(267,1877,904,336),(413,1885,460,0)]:
        edges[canonical(d,t)].add(canonical(v,w))
    return bank,base,basekeys,supports,bits,rows,profiles,axes,shorts,by,edges,set(groups)
def sortkey(ls):return tuple(sorted(ls))
def main():
    cli=argparse.ArgumentParser(description=__doc__)
    for arg in ["roster","seven","horn","forest","pencil_dir","old_dir","output"]:cli.add_argument(arg,type=Path)
    cli.add_argument("--pencil-count",type=int,default=3)
    A=cli.parse_args()
    bank,base,basekeys,supports,bits,rows,profiles,axes,shorts,by,edges,roots=read_data(A)
    print("native tables, signed implications, and baseline loaded",flush=True)
    source_records=json.loads(A.forest.read_text())["records"];new=[];files=[(A.forest.name,digest(A.forest.read_bytes()))]
    for row in source_records:
        C=one_set(row["extra_signed_families"]);check_growth(base,C,row["initial_triple"],row["trace"],row["points"]);new.append(frozenset(C-basekeys))
    for i in range(1,A.pencil_count+1):
        path=A.pencil_dir/f"native4662-bare-signed-clauses-{i:03}.json";J=json.loads(path.read_text())["rows"];files.append((path.name,digest(path.read_bytes())))
        for row in J:
            C=one_set(row["signs"]);ck(C==set(row["cells"]),"pencil encoding");W=row["witness"];check_growth(base,C,W["seed"],W["joins"],W["points"]);new.append(frozenset(C-basekeys))
    old=[]
    for lo in range(0,8453,400):
        js=json.loads((A.old_dir/f"signed-closure-clauses-{lo}.json").read_text())
        old.extend(frozenset(r["cells"])-basekeys for r in js["rows"])
    def matcher(clauses):
        idx=collections.defaultdict(list)
        for i,C in enumerate(clauses):
            ck(bool(C),"bare contradiction")
            idx[min(C,key=lambda k:len(by.get(k,())))].append(i)
        def first(values):
            for k in values:
                for j in idx.get(k,()):
                    if clauses[j]<=values:return j
            return None
        return first
    old_hit,raw_hit=matcher(old),matcher(new)
    extra_abs=[]
    for C in new:
        if len(C)==1:
            k,=C
            if not bit(bits,k):extra_abs.append(k);add_orbit(bits,*divmod(k,N))
    def horn(keys):
        out=set(keys);q=list(keys)
        for k in q:
            for y in edges.get(k,()):
                if y not in out:out.add(y);q.append(y)
        return out
    no_sign=[]
    for a in roots:
        if bit(bits,a):continue
        z=horn([a]);bad=next((k for k in z if bit(bits,k)),None);hit=raw_hit(z)
        if bad is not None or hit is not None:no_sign.append([a,bad,hit])
    no_rows=[]
    for i,L in enumerate(profiles):
        z=horn(L);bad=next((k for k in z if bit(bits,k)),None);hit=raw_hit(z)
        if bad is not None or hit is not None:no_rows.append([*rows[i],bad,hit])
    banned_keys=set(extra_abs)|{k for k,b,c in no_sign};banned_rows={tuple(record[:2]) for record in no_rows}
    for k in banned_keys:add_orbit(bits,*divmod(k,N))
    pairclauses=[C for C in new if len(C)>1]
    anchors=set.union(set(),*(set(C) for C in pairclauses))&roots
    candidates=set();ng=0
    for a in anchors:
        hits=[i for i in by.get(a,()) if rows[i] not in banned_rows]
        if not 0<len(hits)<=32 or a in banned_keys:continue
        ng+=1
        for i in hits:
            for C in pairclauses:
                M=C-profiles[i]
                if len(M)==len(C) or not M:continue
                first=min(M,key=lambda k:len(by.get(k,())))
                for j in by.get(first,()):
                    if not M<=profiles[j] or rows[j] in banned_rows:continue
                    for b in profiles[j]&roots:
                        if b!=a and b not in banned_keys:candidates.add(tuple(sorted([a,b])))
    print(f"{len(new)} clauses, {len(candidates)} candidate native pairs",flush=True)
    def label_conflict(keys):
        T={};zero=set();holes=set()
        for k in keys|basekeys:
            if bit(bits,k):return True
            d,t=divmod(k,N)
            if t:holes.add(rep(t))
            else:zero.add(d)
            for v in arms(d,t):
                if T.get(v,t)!=t:return True
                T[v]=t
        if holes&zero:return True
        for x,y in combinations(zero,2):
            if rep(add(x,y)) in zero or rep(add(x,y,-1)) in zero:return True
        return False
    def physical(x,y):
        if x==y:return None
        if rows[x][0]==rows[y][0]:return ["same support",rows[x][0]]
        shared=axes[x]&axes[y]
        if len(shared)>1:return ["multiple directions",*sorted(shared)[:2]]
        for d in shared:
            if d not in shorts[x] or d not in shorts[y]:return ["shared nonshort axis",d]
        zero=shorts[x]|shorts[y]|{1}
        for a,b in combinations(sorted(zero),2):
            for c in [rep(add(a,b)),rep(add(a,b,-1))]:
                if c in zero:return ["collinear short directions",a,b,c]
        return None
    found=[];prior_count=0;same_horn=0;open_pairs=0
    for a,b in sorted(candidates):
        Q=horn({a,b})
        if label_conflict(Q) or old_hit(Q) is not None or raw_hit(Q) is not None:same_horn+=1;continue
        first=[i for i in by[a] if rows[i] not in banned_rows];second=[i for i in by[b] if rows[i] not in banned_rows]
        pairs=[];uses=False
        for x,y in product(first,second):
            why=physical(x,y)
            if why is None:
                labels=profiles[x]|profiles[y];j=old_hit(labels)
                if j is not None:why=["prior_clause",j]
                else:
                    j=raw_hit(labels)
                    if j is None:break
                    uses=True;why=["new_clause",j]
            pairs.append([rows[x],rows[y],why])
        else:
            if uses:
                found.append({"literals":[a,b],"first_carriers":len(first),"second_carriers":len(second),"cartesian_witnesses":pairs})
            else:prior_count+=1
            continue
        open_pairs+=1
    receipt={"specimen":323,"scope":"Bare native carriers only. Each binary uses a complete Cartesian product of the two mandatory native carriers.", "source_files":files,"input_digest":"b7b6b312739d4c40f1e7e056fb90aa1c580d7533470833aab3c36ba89216ba05","native_rows_before":len(rows),"source_positive_clauses":len(new),"physical_joins":25*len(new),"additional_global_direct_signs":extra_abs,"bare_horn_exclusions":no_sign,"bare_native_exclusions":no_rows,"absolute_size":sum(x.bit_count() for x in bits),"absolute_sha256":digest(bits),"possible_primary_anchors":len(anchors),"tested_anchors":ng,"max_native_primary_carriers":32,"candidate_root_pairs":len(candidates),"already_under_root_horn_or_geometry":same_horn,"all_old_carrier_pairs_eliminated":prior_count,"open_under_this_filter":open_pairs,"physical_clauses":[{"index":j,"canonical_cells":sorted(new[j])} for j in sorted({v[2][1] for r in found for v in r["cartesian_witnesses"] if v[2][0]=="new_clause"})],"derived_binary_exclusions":found}
    A.output.write_text(json.dumps(receipt,separators=(",",":"))+"\n")
    print(json.dumps({k:v for k,v in receipt.items() if k not in ["derived_binary_exclusions","scope","source_files","physical_clauses"]},separators=(",",":")),flush=True)
    print("derived_binary_count",len(found),"carrier_pair_witnesses",sum(len(q["cartesian_witnesses"]) for q in found),flush=True)
if __name__=="__main__":main()
