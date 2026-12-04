"""Cross-check the finite-gap two-endpoint automaton using independent counting engines."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import subprocess
from verify_wide_crossings import cpp, exact_price
HERE=Path(__file__).resolve().parent

def raw(exe,price,low,high,w0,w1):
    return subprocess.run([exe,*map(str,[*price,low,high,w0,w1,0])],
                          check=True,capture_output=True).stdout

def main():
    p=argparse.ArgumentParser();p.add_argument('endpoint',type=Path);p.add_argument('joint',type=Path)
    a=p.parse_args(); cases=[]
    for num,den,lo,hi,w in [(1,2,10,25,82),(5,11,12,24,83),(2,3,18,32,130),(1,2,22,37,137)]:
        expected=exact_price(num,den,lo,hi,w)
        assert expected==cpp(a.endpoint,num,den,lo,hi,w,True)==cpp(a.endpoint,num,den,lo,hi,w,False)
        cases.append(dict(price=[num,den],width=w,nonempty_cells=len(expected),mass=str(sum(expected.values()))))
    more=[]
    for price,lo,hi,w0,w1 in [((28,57),55,62,213,268),((7,15),54,57,218,241),
                              ((1,2),56,59,221,230),((33,58),57,58,227,235)]:
        s=raw(a.endpoint,price,lo,hi,w0,w1)
        assert s==raw(a.joint,price,lo,hi,w0,w1)
        more.append(dict(price=price,budgets=[lo,hi],widths=[w0,w1],nonzero_cells=len(s.splitlines()),
                         output_sha256=sha256(s).hexdigest()))
    original={}
    for pattern in ('exact-crossings-budget*.json','wide-crossings-budget*.json','targeted-crossings-budget*.json'):
        for path in HERE.glob(pattern):
            for r in json.loads(path.read_text())['rows']:
                original[r['budget'],r['width']]=r['bad']
    receipts=[]
    for path in sorted(HERE.glob('endpoint-crossings-budget*.json')):
        doc=json.loads(path.read_text())
        assert doc['source_sha256']==sha256((HERE/'endpoint_crossing.cpp').read_bytes()).hexdigest()
        assert all(sha256((HERE/n).read_bytes()).hexdigest()==v for n,v in doc['dependencies_sha256'].items())
        overlap=0
        for r in doc['rows']:
            k=(r['budget'],r['width'])
            if k in original:
                assert original[k]==r['bad'];overlap+=1
            original[k]=r['bad']
        receipts.append(dict(path=path.name,sha256=sha256(path.read_bytes()).hexdigest(),rows=len(doc['rows']),
                             matched_rows=overlap))
    out=dict(scope='finite arithmetic on unrestricted signed binary words',python_cases=cases,
             separate_lexicographic_counter_cases=more,endpoint_receipts=receipts)
    (HERE/'endpoint-crossing-audit.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out))
if __name__=='__main__':main()
