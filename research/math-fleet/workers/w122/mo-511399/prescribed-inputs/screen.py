from collections import Counter
from math import isqrt,prod
from pathlib import Path
import json,subprocess,sys

def scan(source,bound):
    seeds={tuple(abc):set(marks) for abc,marks in [json.loads(line) for line in Path(source).read_text().splitlines()]}
    controls=[((1,2,53),[1,8,12,25,840]),((1,55,276),[4,8,17,89,4870844])]
    text=''.join(' '.join(map(str,abc))+'\n' for abc in seeds)
    proc=subprocess.run(['./screen',str(bound)],input=text,text=True,check=True,capture_output=True)
    hist=Counter()
    projected=[]
    for line in proc.stdout.splitlines():
        a,b,c,*xs=map(int,line.split())
        abc=(a,b,c);raw=set(xs)
        assert all(x in raw for x in seeds[abc] if x<=bound)
        assert len(xs)==len(raw) and all((lambda y:isqrt(y)**2==y)(prod(s*x+1 for s in abc)) for x in xs)
        all_marks=sorted(raw|seeds[abc])
        for model,witnesses in controls:
            if abc==model: assert all(x in raw for x in witnesses if x<=bound)
        hist[len(all_marks)]+=1
        if len(all_marks)>=3:projected.append([abc,all_marks])
    assert sum(hist.values())==len(seeds)
    print(json.dumps({'models':len(seeds),'direct_input_bound':bound,'mark_histogram_including_seed_marks':hist,'at_least_three':len(projected)},indent=2),file=sys.stderr)
    for row in projected:print(json.dumps(row,separators=(',',':')))

if __name__=='__main__':scan(sys.argv[1],int(sys.argv[2]))
