"""Independent integer-arithmetic checks of the paged and endpoint-pruned counters."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import argparse
import json
import subprocess

HERE=Path(__file__).resolve().parent

def exact_price(a,d,lo,hi,width):
    # Store the absolute lexicographic optimum for each of x and x+1.
    # This direct form avoids relative-state construction and endpoint bounds.
    # The price/slope at x is (aP+(d-a)N, P-N).
    states={((0,0),(a,1)):1}
    b=d-a
    for _ in range(width):
        next_layer=defaultdict(int)
        for ((f,s),(g,r)),n in states.items():
            middle=min((f+a,s+1),(g+b,r-1))
            next_layer[(f,s),middle]+=n
            next_layer[middle,(g,r)]+=n
        states=next_layer
    assert sum(states.values())==1<<width
    out=defaultdict(int)
    for ((f,s),_),n in states.items():
        if f%d==0 and lo<=f//d<=hi and s>0:out[f//d]+=n
    return dict(out)


def cpp(exe,a,d,lo,hi,width,verify):
    r=subprocess.run([exe,str(a),str(d),str(lo),str(hi),str(width),str(width),str(int(verify))],
                     capture_output=True,check=True)
    return {int(line.split()[2]):int(line.split()[4]) for line in r.stdout.splitlines()}


def main():
    arg=argparse.ArgumentParser();arg.add_argument('wide',type=Path);arg.add_argument('targeted',type=Path)
    a=arg.parse_args()
    cases=[]
    for p,d,lo,hi,width in [(1,2,10,25,82),(5,11,12,24,83),(2,3,18,32,130),(1,2,22,37,137)]:
        expected=exact_price(p,d,lo,hi,width)
        assert expected==cpp(a.wide,p,d,lo,hi,width,True)
        assert expected==cpp(a.wide,p,d,lo,hi,width,False)
        assert expected==cpp(a.targeted,p,d,lo,hi,width,False)
        cases.append(dict(a=p,d=d,width=width,budget_range=[lo,hi],nonzero_cells=len(expected),
                          total_crossings=str(sum(expected.values()))))
    original={}
    for f in HERE.glob('exact-crossings-budget*.json'):
        for row in json.loads(f.read_text())['rows']:
            key=row['budget'],row['width']
            assert original.get(key,row['bad'])==row['bad'];original[key]=row['bad']
    overlap=[]
    for pattern in ['wide-crossings-budget*.json','targeted-crossings-budget*.json']:
        for f in sorted(HERE.glob(pattern)):
            n=0
            doc=json.loads(f.read_text())
            assert doc['base_recurrence_sha256']==sha256((HERE/'exact_crossing.cpp').read_bytes()).hexdigest()
            assert all(doc['components_sha256'][k]==sha256((HERE/k).read_bytes()).hexdigest() for k in doc['components_sha256'])
            check=a.targeted if pattern.startswith('targeted') else a.wide
            assert doc['source_sha256']==sha256(check.with_suffix('.cpp').read_bytes()).hexdigest()
            for row in doc['rows']:
                key=row['budget'],row['width']
                if key in original:
                    assert original[key]==row['bad'],key
                    n+=1
                original[key]=row['bad']
            overlap.append(dict(file=f.name,sha256=sha256(f.read_bytes()).hexdigest(),rows=len(doc['rows']),overlap=n))
    (HERE/'wide-crossing-audit.json').write_text(json.dumps(dict(scope='finite integer count audit',
             python_price_distribution_cases=cases,overlap_rows=overlap),indent=2)+'\n')
    print(cases,overlap)
if __name__=='__main__':main()
