"""Generate and independently replay a lower menu for chosen incoming/outgoing slots."""
import argparse
import json
from pathlib import Path
import subprocess
from verify import HERE, verify


def labels(text):
    return tuple(map(int,text.split(','))) if text else ()


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--incoming',type=labels,required=True)
    parser.add_argument('--outgoing',type=labels,required=True)
    parser.add_argument('--start',type=int)
    parser.add_argument('--phases',type=int,default=8)
    parser.add_argument('--limit',type=int,default=16)
    parser.add_argument('--seed',type=int,default=1)
    parser.add_argument('--budget',type=int,default=80000)
    parser.add_argument('--denominators',type=int,default=65)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    si,so=args.incoming,args.outgoing
    assert len(si)==len(so)+1
    assert min(si+so)>=1 and len(set(si))==len(si) and len(set(so))==len(so)
    start=args.start if args.start is not None else max(si+so)+14
    result={'missing_in':si,'missing_out':so,'phases':{}}
    for t in range(start,start+args.phases):
        cmd=[str(HERE/'search'),str(t),str(args.seed),str(args.budget),str(args.limit),str(args.denominators),
             ','.join(map(str,si)),','.join(map(str,so))]
        completed=subprocess.run(cmd,check=True,stdout=subprocess.PIPE,text=True)
        records=[];seen=set()
        for line in completed.stdout.splitlines():
            phase,den,*tail=line.split()
            assert int(phase)==t
            pairs=[tuple(map(int,e.split(','))) for e in tail]
            wiring=verify(t,int(den),pairs,si,so)
            assert tuple(wiring) not in seen
            seen.add(tuple(wiring))
            records.append({'denominator':int(den),'edges':pairs,'wiring':wiring})
        result['phases'][str(t)]=records
        print(f'phase {t}: {len(records)} exact distinct lower wirings')
    args.output.write_text(json.dumps(result,separators=(',',':'))+'\n')

if __name__=='__main__':main()
