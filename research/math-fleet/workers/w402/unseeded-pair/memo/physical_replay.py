"""Verify each problem size, every child of the graph search, and each packed pivot."""
import argparse
import hashlib
import json
from pathlib import Path

def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low

def distance(graph, start):
    result = [99]*len(graph)
    result[start] = 0
    queue = [start]
    for v in queue:
        for w in indices(graph[v]):
            if result[w] == 99:
                result[w] = result[v]+1
                queue.append(w)
    return result

def grow(graph, x, y):
    rows=graph.copy()
    if y==len(rows):
        rows.append(0)
    if y==x or rows[x] & (1<<y):
        raise ValueError("expected a new edge")
    rows[x]|=1<<y
    rows[y]|=1<<x
    return rows

def remove_paths(graph, x, candidates, lengths=(3,7)):
    max_depth = max((k for k in lengths if k<len(graph)), default=0)
    def traverse(v,used,depth):
        nonlocal candidates
        if depth==max_depth or not candidates:
            return
        nearby=graph[v]&~used
        if depth+1 in lengths:
            candidates &= ~nearby
        for w in indices(nearby):
            if not candidates:
                break
            traverse(w,used|(1<<w),depth+1)
    traverse(x,1<<x,0)
    return candidates

class Replay:
    def __init__(self, distance, singletons, tape, packed, closures, path_lengths=(3, 7)):
        self.path_lengths = path_lengths
        self.closures=closures
        self.finished=0
        self.distance=distance
        self.singletons=singletons
        self.tape=tape
        self.packed=packed
        self.cursor=0
        self.bit=0
        self.stats=dict(nodes=0,expanded=0,shortage=0,adjacent_high=0,mark_neighbor=0,
                        short_route=0,intermediate_cycles=0)
    def pivot(self, eligible):
        size=(len(eligible)-1).bit_length()
        k,shift=divmod(self.bit,8)
        if self.bit+size>8*len(self.packed):
            raise ValueError("truncated packed pivot")
        rank=(int.from_bytes(self.packed[k:k+2],"little")>>shift)&((1<<size)-1)
        self.bit+=size
        return eligible[rank]
    def node(self, graph):
        n=len(graph)
        degrees=[row.bit_count() for row in graph]
        high=sum(1<<i for i,d in enumerate(degrees) if d>=4)
        status=None
        for i in indices(high):
            if graph[i]&3:
                status=(21,"mark_neighbor")
                break
            if graph[i]&high:
                status=(22,"adjacent_high")
                break
        if self.distance is not None:
            da,db=distance(graph,0),distance(graph,1)
            if not status and da[1] < self.distance:
                status=(23,"short_route")
        eligible=[i for i,d in enumerate(degrees) if d<(2 if i<2 else 3)]
        if not status and not eligible:
            witness=self.closures[self.finished]
            self.finished += 1
            ring=witness["ring"]
            if graph != witness["rows"] or len(ring)!=16 or len(set(ring))!=16:
                raise ValueError("invalid 16-cycle witness")
            if not all(graph[v]>>ring[(i+1)%16]&1 for i,v in enumerate(ring)):
                raise ValueError("missing 16-cycle edge")
            status=(24,"sixteen")
            self.stats.setdefault("sixteen", 0)
        x=status[0] if status else self.pivot(eligible)
        if self.cursor>=len(self.tape) or self.tape[self.cursor]!=x:
            raise ValueError("packed pivot and explicit source disagree")
        self.cursor+=1
        self.stats["nodes"]+=1
        if status:
            self.stats[status[1]]+=1
            return
        missing=(2 if x<2 else 3)-degrees[x]
        allowed=0
        for y in range(n):
            if y==x or graph[x]>>y&1:
                continue
            if y<2 and degrees[y]>=2 or degrees[y]>=3 and graph[y]&(3|high):
                continue
            if x < 2 and y < 2:
                continue
            if self.distance is not None and min(da[x]+db[y],da[y]+db[x])+1 < self.distance:
                continue
            allowed|=1<<y
        choices=remove_paths(graph,x,allowed,self.path_lengths)
        if choices.bit_count()+21-n<missing:
            self.stats["shortage"]+=1
            return
        self.stats["expanded"]+=1
        def select(current,left,need):
            if not need:
                self.node(current)
            elif left.bit_count()+21-n<need:
                return
            elif not left:
                for _ in range(need):
                    current=grow(current,x,len(current))
                self.node(current)
            else:
                first=next(indices(left))
                group=1<<first
                if not self.singletons and first>=2:
                    group=sum(1<<y for y in indices(left) if y>=2 and current[y]==current[first])
                other=left&~group
                select(current,other,need)
                for take,y in enumerate(indices(group),1):
                    if take>need:
                        break
                    if not remove_paths(current,x,1<<y,self.path_lengths):
                        self.stats["intermediate_cycles"]+=1
                        break
                    current=grow(current,x,y)
                    select(current,other,need-take)
        select(graph,choices,missing)
    def run(self):
        d=self.distance
        graph=[0,0]
        if d is not None:
            graph=[0]*(d+1)
            sequence=[0,*range(2,d+1),1]
            for u,v in zip(sequence,sequence[1:]):
                graph=grow(graph,u,v)
        self.node(graph)
        if self.finished!=len(self.closures):
            raise ValueError('unused 16-cycle witnesses')
        if self.cursor!=len(self.tape) or (self.bit+7)//8!=len(self.packed):
            raise ValueError("unconsumed certificate")
        if self.bit%8 and self.packed[-1]>>(self.bit%8):
            raise ValueError("nonzero padding")
        return dict(bytes=len(self.packed),bits=self.bit,sha256=hashlib.sha256(self.packed).hexdigest(),
                    raw_sha256=hashlib.sha256(self.tape).hexdigest(),**self.stats)

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("directory",type=Path)
    parser.add_argument("distance",type=int,choices=range(2,10))
    parser.add_argument("--singletons",action="store_true")
    args=parser.parse_args()
    stem=("singleton" if args.singletons else "advice")+"-"+str(args.distance)
    raw=(args.directory/(stem+".raw")).read_bytes()
    bits=(args.directory/(stem+".bin")).read_bytes()
    manifest=json.loads((args.directory/"cases.json").read_text())
    case=next(row for row in manifest["cases"] if row["distance"]==args.distance)
    assert not args.singletons
    result=Replay(args.distance,args.singletons,raw,bits,case["closures"]).run()
    assert result['nodes']==case['nodes'] and result['sha256']==case['advice_sha256']
    assert result['raw_sha256']==case['explicit_pivots_sha256']
    result["distance"]=args.distance
    result["singletons"]=args.singletons
    print(json.dumps(result),flush=True)
