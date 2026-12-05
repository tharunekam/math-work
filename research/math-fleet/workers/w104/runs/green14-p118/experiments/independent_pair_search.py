"""Independently replay the red-pair inference using Python integers and explicit progression rows."""
import argparse
import json
from pathlib import Path

BOARD=218
FULL=(1<<BOARD)-1
ROWS=[sum(1<<(a+i*d) for i in range(15)) for d in range(1,16) for a in range(BOARD-14*d)]

def points(bits):
    while bits:
        least=bits&-bits
        yield least.bit_length()-1
        bits ^= least

def thirds(p,r):
    if p==r:return 0
    endings={2*p-r,2*r-p}
    if (p+r)%2==0:endings.add((p+r)//2)
    return sum(1<<q for q in endings if 0<=q<BOARD)
TRI=tuple(tuple(thirds(p,r) for p in range(BOARD)) for r in range(BOARD))

def add_red(graph,r):
    return tuple(old|new for old,new in zip(graph,TRI[r],strict=True))

def solve(red,possible,plan,limit,budget,repeat,cap):
    counts={'splits':0,'leaves':0,'forced_red':0,'forced_blue':0,'new_edges':0}
    graph=(0,)*BOARD
    for r in points(red):graph=add_red(graph,r)

    def visit(red,possible,live,graph,index,rounds=0):
        if counts['splits']>cap:raise RuntimeError('search cap reached')
        if not live:raise RuntimeError('surviving coloring')
        free=possible&~red
        remove=0; best=16; chosen=None; selected_rows=[]
        for mask in live:
            choices=mask&possible
            k=choices.bit_count()
            if k==0:counts['leaves']+=1;return
            if k<best:best=k;chosen=choices.bit_length()-1
            if 1<k<=limit and len(selected_rows)<budget:selected_rows.append(choices)
            if k>1:
                intersection=free
                for r in points(choices):intersection &= graph[r]
                remove |= intersection
        if best>1:
            updated=list(graph)
            before=counts['new_edges']
            for choices in selected_rows:
                for p in points(free):
                    available=choices&~updated[p]
                    if not available:
                        remove |= 1<<p
                        continue
                    excluded=free
                    for r in points(available):
                        excluded &= updated[r] | TRI[p][r]
                    excluded &= ~(updated[p] | 1<<p)
                    for q in points(excluded):
                        updated[p] |= 1<<q; updated[q] |= 1<<p
                        counts['new_edges']+=1
            graph=tuple(updated)
            if remove:
                counts['forced_blue']+=remove.bit_count()
                visit(red,possible&~remove,live,graph,index)
                return
            if counts['new_edges']>before and rounds<repeat:
                visit(red,possible,live,graph,index,rounds+1)
                return
            if index<len(plan) and plan[index]>=0 and free>>plan[index]&1:chosen=plan[index]
        bit=1<<chosen
        if best==1:counts['forced_red']+=1
        else:counts['splits']+=1
        take=tuple(m for m in live if not (m&bit))
        child_index=2*index+1 if index<len(plan) else len(plan)
        new_possible=possible&~graph[chosen]
        for prior in points(red):new_possible &= ~TRI[chosen][prior]
        visit(red|bit,new_possible,take,add_red(graph,chosen),index if best==1 else child_index)
        if best>1:visit(red,possible&~bit,live,graph,child_index+1)
    visit(red,possible,tuple(row for row in ROWS if not row&red),graph,0)
    assert counts['leaves']==counts['splits']+1
    return counts

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('data',type=Path);ap.add_argument('expected',type=Path);ap.add_argument('output',type=Path)
    ap.add_argument('ids',type=int,nargs='+')
    cfg=ap.parse_args();here=Path(__file__).resolve().parent
    want=json.loads(cfg.expected.read_bytes()); sums={r[0]:r[1:] for r in want['rows']}
    raw={int(z[0]):list(map(int,z[1:])) for z in (l.split() for l in cfg.data.read_text().splitlines())}
    done=[]
    for unit in cfg.ids:
        file=here/'chunks'/f'plan-{unit}.json'
        seq=json.load(file.open())['plan_by_split_index'] if file.exists() else json.load((here.parent/'upstream'/f'state-{unit}.json').open())['planner']['plan_by_split_index']
        ds=raw[unit]
        red=sum(v<<(64*i) for i,v in enumerate(ds[:4]));possible=sum(v<<(64*i) for i,v in enumerate(ds[4:]))
        counts=solve(red,possible,seq,want['maximum_row_choices'],want['maximum_rows_per_node'],want.get('maximum_edge_only_rounds',0),30000)
        assert list(counts.values())==sums[unit],(unit,counts,sums[unit])
        done.append({'id':unit,**counts})
        cfg.output.write_text(json.dumps({'compared_to':cfg.expected.name,'results':done},indent=2)+'\n')
        print(unit,counts,flush=True)
if __name__=='__main__':main()
