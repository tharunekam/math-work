from pathlib import Path
import argparse
import hashlib,json,sys,time

class StopSample(Exception):
    pass

def initial_targets(graph,pivot):
    degrees=[row.bit_count() for row in graph]
    high=sum(1<<v for v,d in enumerate(degrees) if d>=4)
    result=0
    for y in range(len(graph)):
        if y==pivot or graph[pivot]>>y&1:
            continue
        if y<2 and degrees[y]>=2 or degrees[y]>=3 and graph[y]&(3|high):
            continue
        if pivot<2 and y<2:
            continue
        result|=1<<y
    return result

def main():
    parser=argparse.ArgumentParser(description="Compare requested-endpoint pruning against the original certificate traversal.")
    parser.add_argument("original",type=Path,help="Directory containing case14 inputs, verify_memo.py, and physical_replay.py")
    parser.add_argument("--output",type=Path,default=Path(__file__).resolve().parent)
    args=parser.parse_args()
    root=args.original.resolve()
    here=args.output.resolve()
    here.mkdir(parents=True,exist_ok=True)
    sys.path.insert(0,str(root))
    from verify_memo import MemoReplay,unpack
    from physical_replay import indices,remove_paths

    def prune(graph,depth,vertex,used,targets,counters):
        counters[0]+=1
        if depth==0:
            return targets&~(1<<vertex)
        for next_vertex in indices(graph[vertex]):
            if not targets:
                return 0
            if not used>>next_vertex&1:
                targets=prune(graph,depth-1,next_vertex,used|(1<<next_vertex),targets,counters)
        return targets

    def full_endpoints(graph,depth,vertex,used,counters,limit):
        counters[0]+=1
        if counters[0]>limit:
            raise StopSample()
        if depth==0:
            return 1<<vertex
        result=0
        for next_vertex in indices(graph[vertex]&~used):
            result|=full_endpoints(graph,depth-1,next_vertex,used|(1<<next_vertex),counters,limit)
        return result


    class Sample(MemoReplay):
        def __init__(self,root,limit):
            super().__init__((root/"case14.raw").read_bytes(),(root/"case14.bin").read_bytes(),
                json.loads((root/"case14.json").read_bytes()),unpack((root/"case14.per").read_bytes()),14)
            self.limit=limit
            self.samples=[]
        def node(self,graph):
            if len(self.samples)>=self.limit:
                raise StopSample()
            self.samples.append((self.cursor,graph.copy(),self.tape[self.cursor]))
            super().node(graph)

    sample=Sample(root,128)
    try:
        sample.run()
    except StopSample:
        pass
    rows=[]
    for position,graph,pivot in sample.samples:
        if pivot>=21:
            continue
        initial=initial_targets(graph,pivot)
        expected=remove_paths(graph,pivot,initial,(3,7,15))
        counters=[0]
        start=time.monotonic()
        actual=initial
        for depth in [3,7,15]:
            actual=prune(graph,depth,pivot,1<<pivot,actual,counters)
        elapsed=time.monotonic()-start
        assert actual==expected,(position,graph,pivot,initial,expected,actual)
        full=[0]
        try:
            endpoints=0
            for depth in [3,7,15]:
                endpoints|=full_endpoints(graph,depth,pivot,1<<pivot,full,200000)
            assert initial&~endpoints==expected
            full_complete=True
        except StopSample:
            full_complete=False
        full_calls=full[0]
        rows.append(dict(position=position,order=len(graph),pivot=pivot,rows=graph,
            initial=initial,remaining=actual,prune_calls=counters[0],prune_seconds=elapsed,
            full_calls=full_calls,full_complete=full_complete))
    record=dict(scope="First 128 preorder nodes of original full marked-graph certificate",
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        original_raw_sha256=hashlib.sha256((root/"case14.raw").read_bytes()).hexdigest(),
        original_metadata_sha256=hashlib.sha256((root/"case14.per").read_bytes()).hexdigest(),
        matched=len(rows),records=rows,
        pruning_calls=sum(x["prune_calls"] for x in rows),
        original_full_calls=sum(x["full_calls"] or 0 for x in rows),
        full_comparisons=sum(x["full_complete"] is True for x in rows))
    (here/"target-pruning-sample.json").write_text(json.dumps(record,indent=2)+"\n")
    print(json.dumps({k:v for k,v in record.items() if k!="records"}),flush=True)
    print("first16",json.dumps([(r["position"],r["order"],r["prune_calls"],r["full_calls"],r["full_complete"]) for r in rows[:16]]),flush=True)

if __name__=="__main__":
    main()
