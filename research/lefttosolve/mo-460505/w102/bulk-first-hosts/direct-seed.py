"""Check a 28-point closure obstruction in every sample-227 residual first host."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations,product
import json
from pathlib import Path
import runpy

SEED=[0,15,56]
ORDER='eed64137710d7f2c9c59de6d0c5daca6fe7ff98bbcb856ad5f3ea74cbb6a285e'
ELIGIBLE='ea2fda7f5a7f02ab42f4a8551e4ffe5e00d99770285638e15d3545981e226d5a'


def digest(obj):
    return sha256(json.dumps(obj,sort_keys=True,separators=(',',':')).encode()).hexdigest()


def domain(src,slow):
    bare,first=slow['source_table'](src)
    pg=[i for i in range(1,2187) if i<=slow['neg'](i)]
    index={x:i for i,x in enumerate(pg)}
    g,h=first
    used={slow['rep'](d) for d in bare if d not in (1,2)} | {slow['rep'](t) for t in bare.values() if t}
    row=json.loads((src/'rigid-bose-screen.json').read_bytes())['survivors'][227]
    Q=[slow['encode'](r+[j]) for r in row['rows'] for j in range(3)]
    realized={slow['rep'](slow['sub'](x,y)) for x,y in combinations(Q,2)}
    line=lru_cache(None)(slow['line'])
    spaces=set()
    for a in pg:
        if a in g:continue
        H=frozenset(g.union(*(line(a,x) for x in g)))
        if H&used==g and H&realized==g&realized:spaces.add(H)
    choices=[]
    for H in spaces:
        for a,v in product(H-g,g-{h}):
            A,B=line(a,h),line(a,v);triangle=g|A|B;short=H-triangle
            if 1 in triangle or short&used or any(1 in line(x,y)-{x,y} for x,y in combinations(short,2)):
                continue
            for sa,sv in product(range(2),repeat=2):
                choices.append(([index[v],index[a],sa,sv],v,a,A-{a},B-{v},short))
    choices.sort(key=lambda r:r[0])
    assert len(choices)==4212 and digest([x[0] for x in choices])==ORDER
    return bare,first,choices


def study(src,verifier,frontier):
    assert __debug__
    slow=runpy.run_path(str(verifier));bare,orbit,choices=domain(src,slow)
    eligible=json.loads(frontier.read_bytes())['eligible_one_based']
    assert digest(eligible)==ELIGIBLE and len(eligible)==1145
    # Search uses a packed ternary addition table and incremental insertion.
    chunks=[[sum(3**k*(((i//3**k)+(j//3**k))%3) for k in range(4))
             for j in range(81)] for i in range(81)]
    def add(x,y):return chunks[x%27][y%27]+27*chunks[x//27][y//27]
    ns=[add(x,x) for x in range(2187)]
    def sub(x,y):return add(x,ns[y])
    traces={};rejections=[];open_ids=[];sizes=Counter()
    for case in eligible:
        indices,v,a,A,B,S=choices[case-1];sa,sv=indices[2:]
        assert [add(216,x) for x in SEED]==[216,231,191]
        D=bare.copy()
        for dirs,t in ((A,ns[a] if sa else a),(B,ns[v] if sv else v),(S,0)):
            for d in dirs:
                for e in (d,ns[d]):assert D.setdefault(e,t)==t
        points=SEED.copy();known=set(points);joins=[]
        total=add(SEED[0],add(SEED[1],SEED[2]))
        nonlinear=any(D.get(sub(x,y),total)!=total for x,y in combinations(SEED,2))
        if nonlinear:
            for j,y in enumerate(points):
                for x in points[:j]:
                    d=sub(x,y)
                    if d not in D:continue
                    z=sub(D[d],add(x,y))
                    if z not in known:
                        joins.append([x,y,z]);points.append(z);known.add(z)
                        if len(points)==28:break
                if len(points)==28:break
        # Replay with a separately constructed table and independent per-digit arithmetic.
        digits=lambda x:[(x//3**k)%3 for k in range(6,-1,-1)]
        direct=slow['assigned_table'](bare,orbit,{'orbit':0,'vertex_a':digits(a),'vertex_v':digits(v),'signs':[sa,sv]})
        assert direct==D
        seed_nonlin=any(direct.get(slow['sub'](x,y),total)!=total for x,y in combinations(SEED,2))
        assert nonlinear==seed_nonlin
        reached=set(SEED)
        for x,y,z in joins:
            assert x!=y and x in reached and y in reached and z not in reached
            dd=slow['sub'](x,y)
            assert dd in direct and z==slow['sub'](direct[dd],slow['add'](x,y))
            reached.add(z)
        assert reached==known
        if len(reached)==28:
            assert nonlinear and len(joins)==25
            key=digest(joins)
            traces[key]=joins;rejections.append([case,key])
        else:
            if nonlinear:
                assert all(slow['sub'](x,y) not in direct or slow['sub'](direct[slow['sub'](x,y)],slow['add'](x,y)) in reached
                           for x,y in combinations(reached,2))
            open_ids.append(case)
        sizes[len(reached)]+=1
    assert sorted(open_ids+[i for i,_ in rejections])==eligible
    return {'sample':227,'orbit':0,'catalogue_commit':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce',
            'frontier_commit':'3019bc7f43d574ee1137adf01f9e5c9312aa7308','order_sha256':ORDER,
            'input_sha256':ELIGIBLE,'input_count':len(eligible),'seed':SEED,
            'excluded_count':len(rejections),'remaining_count':len(open_ids),'closure_size_counts':dict(sizes),
            'certificate_traces':traces,'excluded_one_based_with_trace':rejections,'remaining_one_based':open_ids,
            'excluded_ids_sha256':digest([i for i,_ in rejections]),'remaining_ids_sha256':digest(open_ids),
            'ambient_completion_proved':False}

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--inputs',type=Path,required=True);p.add_argument('--verifier',type=Path,required=True)
    p.add_argument('--frontier',type=Path,required=True);p.add_argument('--output',type=Path,required=True)
    a=p.parse_args();result=study(a.inputs,a.verifier,a.frontier)
    a.output.write_text(json.dumps(result,sort_keys=True,separators=(',',':'))+'\n')
    print('cases',result['input_count'],'excluded',result['excluded_count'],'remaining',result['remaining_count'],
          'distinct traces',len(result['certificate_traces']),'sizes',result['closure_size_counts'])
