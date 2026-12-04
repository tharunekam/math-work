"""Re-evaluate all High nodes and encode full ranks and sparse boundary fixes."""
from collections import Counter
import hashlib
import json
from math import prod
from pathlib import Path
import sys
import time
from complete_high_trace import BASE,Trace,sha_file
from quantized_cutoff_exact import round_cutoff
from rank_cutoff_experiment import Bits,decode_codes
sys.path.insert(0,str(BASE.parent/"search_acceleration"))
from candidate_window_v9 import WindowModel


class GuardWindow(WindowModel):
    """Prepare the identical frozen indexed interval without running bisection."""
    def prepare(self,X,params,N):
        S,Z,opens,capacity=params
        high=max(5,N)
        while not self.rough(params,high):
            high*=2
            assert high.bit_length()<=512
        H=round_cutoff(N,high,8)
        self.window_X=X
        self.window_bounds=N,16*H
        self.primes=[]
        self.entries=[]
        known=set(X)
        for p in self.range_candidates(X,opens,S,N,16*H):
            if self.skip(p,known,S,Z):
                continue
            ids=tuple(i for i,q in enumerate(opens) if (p+1)%q==0)
            self.primes.append(p)
            self.entries.append((p,ids,self.cached_weight(p)))
        self.three_capacity=max(0,capacity-int(not any(self.seed(p) for p in X)))
        self.lhs=(self.pow256+1)*2188*S
        self.rhs=2*self.pow256*2187*Z
        return H


def decimal_cost(bits,record_ends,block_count):
    big=int.from_bytes(bits.data,"little")
    digits=size=0
    digest=hashlib.sha256()
    bounds=[0]+record_ends
    for j in range(0,len(record_ends),block_count):
        a,b=bounds[j],bounds[min(j+block_count,len(record_ends))]
        n=(1<<(b-a))+((big>>a)&((1<<(b-a))-1))
        literal=str(n)
        line=("private def rankBlock%05d : Nat := %s\n"%(j//block_count,literal)).encode()
        digits+=len(literal);size+=len(line);digest.update(line)
    return {"nodes_per_declaration":block_count,"decimal_digits":digits,
            "declaration_source_bytes":size,"declaration_source_sha256":digest.hexdigest()}


def main():
    t=Trace();t.load()
    m=GuardWindow("high",(BASE/"SevenArith.snapshot.lean").read_text(),2**21,7,16,8,True,True,
                  mersenne_odd_tail=True,mersenne_window=True,reserved_none=True,residue_modulus=1155)
    rank=Bits();corr=Bits()
    ends=[];stored_codes=[]
    active=bytearray(t.n);active[0]=1
    counts=Counter();pruned=Counter();exceptions=[]
    last_correction=-1
    trace=hashlib.sha256()
    started=time.monotonic()
    for i,X,N,U in t.preorder():
        H=m.prepare(X,p:=m.params(X),N)
        assert m.sharp(X,p,U,16*U)
        kids=m.live_children(N,U); k=len(kids); assert k==t.degree[i]
        ids=[]; current=i+1
        for q in kids:
            assert t.parent[current]==i and t.incoming[current]==q
            ids.append(current);current+=t.count[current]
        assert current==i+t.count[i]
        low=max(5,N)
        def ok(v):
            if v not in cache:cache[v]=m.sharp(X,p,v,16*v)
            return cache[v]
        cache={U:True}
        broad=m.live_children(low,H)
        assert broad[:k]==kids
        if ok(low):
            auto=low
        else:
            auto=H
            for q in broad:
                if ok(q):auto=q;break
                if ok(q+1):auto=q+1;break
        accepted=ok(auto)
        auto_kids=m.live_children(N,auto)
        a=len(auto_kids)
        assert auto_kids[:k]==kids or kids[:a]==auto_kids
        cat="rejected" if not accepted else "equal" if a==k else "smaller" if a<k else "larger"
        counts[cat]+=1
        if active[i]:
            pruned[cat]+=1
            corrected=not accepted or a>k
            selected=U if corrected else auto
            if corrected:
                exceptions.append({"id":i,"X":X,"N":N,"U":U,"auto_U":auto,
                                   "old_arity":k,"auto_arity":a,"reason":cat})
            for child in ids[:k if corrected else a]:active[child]=1
            trace.update((json.dumps([i,selected,m.live_children(N,selected)],separators=(",",":"))+"\n").encode())
        # Preserve the full frozen shape in both alternative encodings.
        rankU=N if k==0 and N>=5 and ok(N) else broad[k] if k<len(broad) else H
        explicit=None
        shift=max(0,(U-N).bit_length()-8)
        mantissa=(U-N)>>shift
        assert U==N+(mantissa<<shift) and shift<64
        if not ok(rankU):
            explicit=mantissa,shift
            counts["rank_fallback"]+=1
        else:assert m.live_children(N,rankU)==kids
        rank.emit(k,explicit);ends.append(rank.n);stored_codes.append((k if explicit is None else None,explicit))
        if cat!="equal":
            # A sorted sparse map from frozen preorder ID to exact quantized U.
            corr.gamma(i-last_correction);last_correction=i
            corr.bit(mantissa!=0)
            if mantissa:corr.field(mantissa,8);corr.field(shift,6)
    for expected,(k,e,at) in zip(stored_codes,decode_codes(rank.data,t.n),strict=True):assert expected==(k,e)
    assert at==rank.n
    sys.set_int_max_str_digits(2000000)
    fixnum=(1<<corr.n)+int.from_bytes(corr.data,"little")
    sparse_line=("private def frozenCorrections : Nat := %s\n"%fixnum).encode()
    # Fixed-coordinate overrides for the independently pruned tree are directly
    # renderable. All other states use the ordinary boundary policy.
    branches=[]
    for e in exceptions:
        xs="["+",".join(str(x) for x in e["X"])+"]"
        branches.append(f"  if N == {e['N']} && X == {xs} then {e['U']} else\n")
    source=("private def correctedCut (X : List Nat) (N : Nat) : Nat :=\n"+"".join(branches)
            +"  SevenHigh.AutomaticCutoff.boundaryCut globalGuard 16 X N\n").encode()
    (BASE/"complete_high_rank.bin").write_bytes(rank.data)
    (BASE/"complete_high_sparse.bin").write_bytes(corr.data)
    (BASE/"complete_high_boundary_exceptions.json").write_text(json.dumps(exceptions,separators=(",",":"))+"\n")
    (BASE/"complete_high_boundary_override.txt").write_bytes(source)
    report={"scope":"Arithmetic replay and packing of the complete High tree. Kernel verification remains pending.",
        "tree_manifest_sha256":sha_file(BASE/"complete_high_tree.manifest.json"),
        "sources":{str(p.relative_to(BASE.parent)):sha_file(p) for p in (
            BASE/"complete_high_encoding.py",BASE/"complete_high_trace.py",BASE/"rank_cutoff_experiment.py",
            BASE.parent/"search_acceleration/candidate_window_v9.py",BASE.parent/"proof_composition/automatic/AutomaticCutoff.lean")},
        "nodes":t.n,"all_original_guards_and_children_pass":True,"all_rank_records_roundtrip":True,
        "rank_bits":rank.n,"rank_bytes":len(rank.data),"rank_sha256":hashlib.sha256(rank.data).hexdigest(),
        "rank_declarations":[decimal_cost(rank,ends,k) for k in (1024,4096)],
        "boundary_counts":dict(counts),"pruned_reachable_nodes":sum(pruned.values()),"pruned_counts":dict(pruned),
        "pruned_trace_sha256":trace.hexdigest(),"pruned_fallback_states":len(exceptions),
        "pruned_override_exact_ascii_source_bytes":len(source),"pruned_override_sha256":hashlib.sha256(source).hexdigest(),
        "frozen_shape_sparse_bits":corr.n,"frozen_shape_sparse_sha256":hashlib.sha256(corr.data).hexdigest(),
        "frozen_shape_one_declaration_bytes":len(sparse_line),"arithmetic_seconds":time.monotonic()-started,
        "kernel_verified":False}
    out=BASE/"complete_high_encoding.receipt.json"
    out.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({k:v for k,v in report.items() if k!="sources"},indent=2))


if __name__=="__main__":
    main()
