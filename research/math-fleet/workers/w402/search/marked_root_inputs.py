"""Recover every row before its registered guard and search for cross-row positive copies."""
from pathlib import Path
import json,sys
worker=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(worker/'search'))
from check_growth_physical import inputs,neighbors_of,add_edge
from geodesic_surplus import packed_rows
from pack_growth_bank import rows_of_addresses
distance=int(sys.argv[2]);s,plan=inputs(worker,distance)
for i,((order,edges,pivot,_,_),addresses) in enumerate(zip(packed_rows(s),rows_of_addresses(s,plan),strict=True)):
    orig = neighbors_of(order,edges)
    for v,addr in enumerate(addresses):
        if addr:
            n=max(order,v+1);r=add_edge(orig,pivot,v)[:n];print('G',sum(x.bit_count() for x in r)//2,n,i,v,addr,*r)
    r=orig[:order];print('S',sum(x.bit_count() for x in r)//2,order,i,-1,0,*r)
