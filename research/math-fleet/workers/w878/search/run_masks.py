"""Run the exact C++ search for disjoint canonical excess-mask cases."""
import argparse, gzip,json,subprocess,sys
from pathlib import Path
from time import monotonic
from partial_patterns import representatives

def run(mask, node_limit):
    root=Path(__file__).resolve().parent
    cases=root/f'cases-{mask}.txt'
    count=0
    with cases.open('w') as f:
        for a,b in representatives(mask):
            f.write(str(mask)+' '+''.join(format(x,'x') for x in a)+' '+''.join(format(x,'x') for x in b)+'\n')
            count+=1
    progress=root/f'complete-{mask}.statistics.json'
    audit=root/f'complete-{mask}.rows.gz'
    out=root/f'complete-{mask}.solutions'
    clock=monotonic()
    cmd=[str(root/'complete'),str(cases),str(node_limit),str(out)]
    tally={'mask':mask,'representatives':count,'complete':0,'partial':0,'solutions':0,'nodes':0}
    with gzip.open(audit,'wt') as wr,subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True) as ps:
        for line in ps.stdout:
            a=line.split();tally[a[3]]+=1;tally['nodes']+=int(a[4]);tally['solutions']+=int(a[5]);wr.write(line)
            if (tally['complete']+tally['partial'])%250==0:
                progress.write_text(json.dumps(tally)+'\n')
        assert ps.wait()==0
    tally['elapsed_seconds']=round(monotonic()-clock,3)
    assert tally['complete']+tally['partial']==count
    progress.write_text(json.dumps(tally)+'\n')
    print(json.dumps(tally),flush=True)

if __name__=='__main__':
    cli=argparse.ArgumentParser();cli.add_argument('masks',type=int,nargs='+');cli.add_argument('--node-limit',type=int,default=0)
    opt=cli.parse_args()
    for mask in opt.masks:run(mask,opt.node_limit)
