"""Independently replay complete lower-order decision trees over the integers."""
import argparse,gzip,hashlib,itertools,json
from pathlib import Path

def require(ok,reason):
    if not ok:raise ValueError(reason)

def verify_nodes(c,n,base,goal,listed,cap):
    V=range(n)
    PAIRS=list(itertools.combinations(V,2))
    TRIPLES=list(itertools.combinations(V,3))
    P_RANK={p:i for i,p in enumerate(PAIRS)}
    N=len(PAIRS)
    old=[e for i,e in enumerate(TRIPLES) if base>>i&1]
    want=goal-len(old); missing=N-want
    triangles=[[P_RANK[p] for p in itertools.combinations(e,2)] for e in old]
    stars=[[i for i,p in enumerate(PAIRS) if u in p] for u in V]
    bounds=[max(0,want-sum(u in e for e in old)) for u in V]
    # The concatenation uses exactly the same row representation as in Lean.
    # Each coefficient counts an index at most once even if it is in both stars.
    families=stars.copy()
    if cap is not None:
        families.extend(stars[u]+stars[v] for u,v in PAIRS)
        bounds.extend(max(0,goal-cap-sum(u in e or v in e for e in old)) for u,v in PAIRS)
    require(c["clauses"]==triangles and c["stars"]==families and c["lower"]==bounds,"incomplete degree or triangle model")
    require((c["n"],c["size"],c["need"],c["budget"],c["old_count"],c["goal"],c.get("pair_cap"))==(n,N,want,missing,len(old),goal,cap),"wrong model dimensions")
    require([int(x) for x in c["listed"]]==listed,"incorrect excluded or missing positive masks")
    all_i=range(N)
    fixed=[(-1,1,q) for q in triangles]+[(-1,1,[i for i in all_i if m>>i&1]) for m in listed]
    fixed.extend((0,1,[i]) for i in all_i)
    fixed.extend((1,-1,[i]) for i in all_i)
    fixed.extend([(missing,-1,all_i),(-missing,1,all_i)])
    fixed.extend((len(set(q))-d,-1,tuple(sorted(set(q)))) for q,d in zip(families,bounds))
    nodes=c["nodes"]; visited=set(); leaves=0; stack=[(len(nodes)-1,(),0)]
    while stack:
        j,path,assigned=stack.pop()
        require(0<=j<len(nodes) and j not in visited,"repeated or invalid tree node")
        visited.add(j); node=nodes[j]
        if set(node)=={"split"}:
            i,left,right=node["split"]
            require(0<=i<N and not (assigned>>i&1) and 0<=left<j and 0<=right<j and left!=right,"invalid split")
            stack.extend([(left,((0,-1,(i,)),)+path,assigned | (1<<i)),(right,((-1,1,(i,)),)+path,assigned | (1<<i))])
            continue
        require(set(node)=={"leaf"},"invalid node type")
        leaves+=1; constant=0; coeff=[0]*N; seen=set()
        for ri,w in node["leaf"]:
            require(type(ri) is int and type(w) is int and w>0 and ri not in seen and 0<=ri<len(path)+len(fixed),"invalid dual term")
            seen.add(ri);a,sign,support=path[ri] if ri<len(path) else fixed[ri-len(path)]
            constant+=a*w
            for i in support: coeff[i]+=sign*w
        require(constant<0 and not any(coeff),"non-contradictory dual leaf")
    require(len(visited)==len(nodes)==2*leaves-1,"incomplete decision partition")
    return len(nodes),leaves


def parents(n,path):
    if n==6:
        triples=list(itertools.combinations(range(5),3))
        forbidden=[sum(1<<triples.index(t) for t in itertools.combinations(q,3)) for q in itertools.combinations(range(5),4)]
        return [m for m in range(1<<10) if m.bit_count()==7 and all(m&q!=q for q in forbidden)]
    data=json.loads(gzip.decompress(path.read_bytes()))
    blocks=sorted((int(k.split('e')[1]),v) for k,v in data.items() if k.startswith(f's{n-1}e'))
    return [int(s[::-1],2) for _,rows in blocks for s in rows]

def expected(n,old,maps):
    aggregate={}
    for p in maps:
        data=gzip.decompress(p.read_bytes())
        if p.name.startswith('map_s'):
            chunks={p.name.split('.')[0]:data.decode().splitlines()}
        else: chunks=json.loads(data)
        for tag,traces in chunks.items():
            prefix=f'map_s{n}e'
            if not tag.startswith(prefix):continue
            goal=int(tag[len(prefix):])
            for i,base in enumerate(old):
                if n*base.bit_count()>=(n-3)*goal:
                    require((goal,i) not in aggregate,'repeated class')
                    aggregate[goal,i]=[]
            for line in traces:
                j,bits,_,_=line.split()
                aggregate[goal,int(j)].append(int(bits[::-1],2))
    return {key:sorted(xs) for key,xs in aggregate.items()}

def replay(n,old,required,dirs,partial=False):
    roots={};total_nodes=0;total_leaves=0;positive=0
    cap={6:None,7:None,8:None,9:23,10:36,11:54,12:75}[n]
    for folder in dirs:
        for p in sorted(x for x in folder.rglob(f'CensusN{n}E*P*.json*') if x.name.endswith(('.json','.json.gz'))):
            tag=p.name.split('.')[0]
            goal,index=map(int,tag.split('E')[1].split('P'))
            require((goal,index) in required and tag not in roots,'unexpected or repeated root')
            raw=p.read_bytes(); blob=json.loads(gzip.decompress(raw) if p.suffix=='.gz' else raw);c=blob['certificate']
            require(int(c['base'])==old[index],'wrong original parent mask')
            links=required[goal,index];require(len(links)==len(set(links)),'duplicate positive link')
            nodes,leaves=verify_nodes(c,n-1,old[index],goal,links,cap)
            roots[tag]=hashlib.sha256(p.read_bytes()).hexdigest()
            total_nodes+=nodes;total_leaves+=leaves;positive+=len(links)
    missing=[f'CensusN{n}E{goal}P{index}' for goal,index in sorted(required) if f'CensusN{n}E{goal}P{index}' not in roots]
    if not partial: require(not missing,'missing certificate roots')
    return {'order':n,'cases':len(roots),'nodes':total_nodes,'leaves':total_leaves,'positive_links':positive,'required_cases':len(required),'missing_cases':missing,'input_cap':cap,'archive_sha256':roots}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('order',type=int);ap.add_argument('parents',type=Path);ap.add_argument('--maps',nargs='+',type=Path,required=True);ap.add_argument('--directories',nargs='+',type=Path,required=True)
    ap.add_argument('--allow-partial',action='store_true',help='Permit an incomplete checkpoint and report each missing case.'); a=ap.parse_args();base=parents(a.order,a.parents); print(json.dumps(replay(a.order,base,expected(a.order,base,a.maps),a.directories,a.allow_partial),sort_keys=True))
