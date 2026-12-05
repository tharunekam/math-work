"""Build the explicit square-inventory atlas for perfect-square and oblong source graphs."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
import re
from urllib.request import urlopen

from asqas_mitm import coefficients
from balance import check_box
from bouwkamp import decode
from complete_networks import network_key
from half_squares import JANDHYALA, load_oblongs
from lift import families
from perfect_square_pairs import DIGEST
from periodic_networks import periodic_network

def original_sources(order):
    raw=urlopen(JANDHYALA+f"ref/bk{order}.txt",timeout=60).read()
    assert sha256(raw).hexdigest()==DIGEST[str(order)]
    for idx,line in enumerate(raw.decode().splitlines(),1):
        if not line.strip():continue
        code=re.search(r"\(.*",line).group(0)
        side=sum(map(int,code.lstrip("(").split(")")[0].split(",")))
        _,_,_,g=decode(f"Order {order}, {side} by {side}: {code}")
        yield idx,side,g

def make(order,cap,shard,shards,dest):
    seen=set();stats=Counter()
    def save(out,m,s,src,g):
        if m in seen:return
        assert m==sum(1<<(k-1) for k,x,y,w,h in g) and m.bit_count()==len(g)
        check_box(s,s,g)
        seen.add(m)
        print(json.dumps([str(m),s,src,g],separators=(",",":")),file=out)
    with gzip.open(dest,"wt",encoding="utf8") as out:
        if order:
            for idx,side,g in original_sources(order):
                if (idx-1)%shards!=shard:continue
                stats["sources"]+=1
                try:t=coefficients(g)
                except (ValueError,TypeError,IndexError,StopIteration):
                    stats["other_cut_rank"]+=1;continue
                assert t[-1]==0
                for m,s,boxes in periodic_network(t,cap,stats):save(out,m,s,[order,idx],boxes)
                if stats["sources"]%20==0:print(json.dumps({"documents":len(seen),**stats}),flush=True)
        else:
            data=load_oblongs(248)
            for n,templates in sorted(data.items()):
                for j,g in enumerate(templates):
                    if len(g)>24:continue
                    stats["sources"]+=1
                    done=set()
                    for axis in (None,0,1):
                        key=network_key(n,n+1,g,axis)
                        if key in done:continue
                        done.add(key);stats["cut_models"]+=1
                        for s,labels,boxes in families(n,g,cap,axis):
                            m=sum(1<<(k-1) for k in labels)
                            save(out,m,s,["oblong",n,j,axis],boxes)
    print(json.dumps({"order":order,"shard":shard,"shards":shards,"cap":cap,"distinct":len(seen),"counts":dict(stats)}),flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--order",type=int,default=0);p.add_argument("--cap",type=int,default=96)
    p.add_argument("--shard",type=int,default=0);p.add_argument("--shards",type=int,default=1)
    p.add_argument("--out",required=True);a=p.parse_args()
    make(a.order,a.cap,a.shard,a.shards,a.out)
