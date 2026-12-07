"""Find and certify the largest progression-free subsets of the surviving 42-site boards."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import hashlib, io, json, os, time
r=Path(__file__).resolve().parent
input_file=r/'balanced-crossings.tsv';target=r/'exact-subboards.tsv'
assert hashlib.sha256(input_file.read_bytes()).hexdigest()=='2b7a81ddeb124fb4dd8d935612e96a08716bd31804c753d7337091a3403429f6'
start=time.monotonic()
sizes=Counter();balance=Counter();gaps=Counter();lower40=set();n=0;nodes=0
with io.StringIO() as out:
    for line in input_file.read_text().splitlines():
        l,rword,_,_=map(int,line.split())
        board=l|(int(f'{rword:045b}'[::-1],2)<<45)
        assert board.bit_count()==42
        edges=[]
        for d in range(1,30):
            starts=board&(board>>d)&(board>>(2*d))&(board>>(3*d))
            while starts:
                p=starts&-starts;starts^=p
                edges.append(p|(p<<d)|(p<<(2*d))|(p<<(3*d)))
        containing={1<<i:sum((1<<k) for k,e in enumerate(edges) if e>>i&1) for i in range(90)}
        inc=[sum((1<<k) for k,j in enumerate(edges) if e&j) for e in edges]
        @lru_cache(None)
        def erase(active):
            if not active:return 0
            k=(active&-active).bit_length()-1
            edge=edges[k];choices=[]
            while edge:
                p=edge&-edge;edge^=p
                choices.append(p|erase(active&~containing[p]))
            return min(choices,key=lambda m:(m.bit_count(),m))
        @lru_cache(None)
        def packing(active):
            if not active:return 0
            bit=active&-active;k=bit.bit_length()-1
            x=bit|packing(active&~inc[k]);y=packing(active^bit)
            return x if x.bit_count()>=y.bit_count() else y
        all_edges=(1<<len(edges))-1
        cut=erase(all_edges);matched=packing(all_edges);ind=board^cut
        assert not any(ind&(ind>>d)&(ind>>(2*d))&(ind>>(3*d)) for d in range(1,30))
        used=0
        for k,e in enumerate(edges):
            if matched>>k&1:
                assert not used&e;used|=e
        number=ind.bit_count();pack=matched.bit_count()
        assert 42-number>=pack>=2
        sizes[number]+=1;gaps[42-number-pack]+=1
        if number==40:
            lower40.add(ind);balance[((ind&((1<<45)-1)).bit_count(),(ind>>45).bit_count())]+=1
        print(l,rword,number,cut,matched,file=out)
        nodes+=erase.cache_info().currsize;n+=1
        erase.cache_clear();packing.cache_clear()
    answer=out.getvalue()
assert n==4433
tmp=target.with_suffix('.pending');tmp.write_text(answer);os.replace(tmp,target)
report=dict(input_sha256=hashlib.sha256(input_file.read_bytes()).hexdigest(),report_sha256=hashlib.sha256(target.read_bytes()).hexdigest(),
    script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),boards=n,maximum_sizes=dict(sorted(sizes.items())),distinct_size40_witnesses=len(lower40),
    deletion_packing_gaps=dict(sorted(gaps.items())),size40_chosen_half_counts={str(k):v for k,v in balance.items()},minimum_transversal_subproblems=nodes,
    seconds=round(time.monotonic()-start,2),exit_status=0)
(r/'exact-subboards.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True)
