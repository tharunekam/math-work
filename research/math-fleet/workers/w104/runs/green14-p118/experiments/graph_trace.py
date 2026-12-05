"""Build an exact row/point refutation from raw pins using explicit singleton and empty rows."""
import argparse
import json
from pathlib import Path
from independent_pair_search import BOARD,ROWS,add_red
from make_probe_branch import literal_list

root=Path(__file__).resolve().parent.parent
COORDS=[(a,d) for d in range(1,16) for a in range(BOARD-14*d)]
def make(pins, plan):
    def take(s,p,red):
        known,blue,graph=s
        if red:return known|1<<p, blue|graph[p], add_red(graph,p)
        return known, blue|1<<p, graph
    state=(0,0,(0,)*BOARD)
    for p,v in reversed(pins):state=take(state,p,v)
    nodes=[]
    def add(r):
        nodes.append(r)
        return len(nodes)-1
    def search(s,live,index):
        red,blue,_=s
        best=16;selected=None
        for i in live:
            mask=ROWS[i]&~blue
            size=mask.bit_count()
            if not size:return add(['conflict',*COORDS[i]])
            if size<best:
                best=size;selected=i;point=mask.bit_length()-1
        if selected is None:raise RuntimeError('unrefuted coloring')
        if best>1 and index<len(plan):
            p=plan[index]
            if p>=0 and not ((red|blue)>>p&1):point=p
        remaining=[i for i in live if not ROWS[i]>>point&1]
        next_index=2*index+1 if index<len(plan) else len(plan)
        yes=search(take(s,point,True),remaining,index if best==1 else next_index)
        if best==1:return add(['singleton',*COORDS[selected],point,yes])
        no=search(take(s,point,False),live,next_index+1)
        return add(['branch',point,yes,no])
    live=[i for i,m in enumerate(ROWS) if not m&state[0]]
    rt=search(state,live,0)
    count={tag:sum(r[0]==tag for r in nodes) for tag in ['conflict','singleton','branch']}
    assert count['conflict']==count['branch']+1
    return {'pins':pins,'root':rt,'nodes':nodes,'count':count}

def generate(item, output, case):
    code=['import GraphCertificate',f'namespace Green14Packed.Sweep.RowExclusions.Trace{case}',
          'open Green14Packed.Sweep.Iteration','set_option maxRecDepth 30000','set_option maxHeartbeats 0',
          'def pins : List (Fin 218 × Bool) := '+literal_list(item['pins'])]
    for i,(tag,*x) in enumerate(item['nodes']):
        if tag=='conflict':s=f'.conflict (boardRow {x[0]} {x[1]})'
        elif tag=='singleton':s=f'.singleton (boardRow {x[0]} {x[1]}) {x[2]} t{x[3]}'
        else:s=f'.branch {x[0]} t{x[1]} t{x[2]}'
        code.append(f'def t{i} : GraphTrace := {s}')
    code.extend([f'theorem close : SolvedPins pins := graphTrace_solves pins t{item["root"]} (by decide +kernel)',
                 '#print axioms close',f'end Green14Packed.Sweep.RowExclusions.Trace{case}'])
    out=output/f'GraphTrace{case}.lean'
    out.write_text('\n'.join(code)+'\n')
    return out

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('case',type=int);ap.add_argument('paths',type=Path);ap.add_argument('output',type=Path)
    args=ap.parse_args();args.output.mkdir(exist_ok=True,parents=True)
    paths=json.load(args.paths.open())
    pins=[[118,True],[217,True]]+[[p,False] for p in range(108,118)]+paths[str(args.case)]
    f=root/'experiments'/'chunks'/f'plan-{args.case}.json'
    plan=json.load(f.open())['plan_by_split_index'] if f.exists() else []
    trace=make(pins,plan);out=generate(trace,args.output,args.case)
    packed=args.output/f'graphtrace-{args.case}.json'
    packed.write_text(json.dumps(trace,separators=(',',':'))+'\n')
    print(args.case,trace['count'],out.stat().st_size,packed.stat().st_size,flush=True)
