"""Build the W126 explicit W93 RUP proof from the original trace and geometric inputs."""
from argparse import ArgumentParser
from collections import Counter
import gzip
from hashlib import sha256
from pathlib import Path

from encoding import ar,numeral,table
from inputs import original
from local_dictionary import rowwords
from rules import numeric_rules
from slices import reslice,source_groups

D=Path(__file__).resolve().parent

def check(x,h):
    if sha256(x).hexdigest()!=h:raise ValueError('SHA-256 mismatch: '+h)

def build(f,cnf,trace):
    check(f.read_bytes(),'eb909d9d140a793f1073810ee5c33d2ea08450b1e17a386f3c6155939591b289')
    check(cnf.read_bytes(),'6348bd141690d28532df0e78a9156add3f7bec634fd133fada1257ca56131613')
    raw=gzip.decompress(trace.read_bytes())
    check(raw,'e5b77036338e6ad6da0b6a22d9209cdf898d232fe8abe8703c1b0e284154cd19')
    ids,cs,ls,b=original(cnf,trace);pos={x:i for i,x in enumerate(ids)};rows=[]
    for line in raw.splitlines():
        w=list(map(int,line.split()));rows.append([pos[j] for j in w[w.index(0,1)+1:-1]])
    adj=[set() for _ in rows];reads=Counter()
    for i,r in enumerate(rows):
        for j in r:
            if j>=b:adj[i].add(j-b);adj[j-b].add(i);reads[j-b]+=1
    first,_,_=rowwords(ls[b:],set());weights=[len(numeral(v))-1 for v in first]
    order=sorted(range(len(rows)),key=lambda j:(-(weights[j]+1)/(1+len(adj[j])),j))
    chosen=set()
    for j in order:
        if not chosen&adj[j]:chosen.add(j)
    def work(j):return (reads[j]+1)*sum(len(ls[i]) for i in rows[j])
    restore=sorted(chosen,key=lambda j:(-work(j)/max(1,weights[j]),-work(j),j));chosen.difference_update(restore[:353])
    W,A,B=rowwords(ls[b:],chosen)
    stored='\n'.join(table('learned',W,64)+[ar('learnedA',A),ar('learnedB',B)])+'\n'
    rule=(D/'RuleDecode.lean.in').read_text().strip()+'\n'
    rule=rule.replace('@@RULES@@','\n'.join(numeric_rules(cnf.read_bytes(),[j-1 for j in ids[:b]],cs)))
    s=f.read_text();left=s.index('def lit0 :');right=s.index('def reason0 :',left)
    s=s[:left]+rule+stored+(D/'LocalLiterals.lean.in').read_text()+f'def litList (i : Nat) : List Nat := if i < {b} then baseList i else learnedList (i - {b})\n'+s[right:]
    a=s.index('def db (i : Nat)');z=s.index('def hints (i : Nat)',a)
    s=s[:a]+(D/'Boundary.lean.in').read_text()+s[z:]
    s=s.replace('The W93 H3 replay and adapter are reused with the H1 signs and independent trace.',
        'W93 supplies the geometric bridge and sound RUP replay. W126 reconstructs the H1 trace.')
    return source_groups(reslice(s,160),192,b)
if __name__=='__main__':
    parser=ArgumentParser()
    for n in ['direct','cnf','trace','out']:parser.add_argument(n,type=Path)
    a=parser.parse_args();s=build(a.direct,a.cnf,a.trace);a.out.write_text(s)
    check(s.encode(),'c8b0ddab4eef1be880d24873fae02e0a9033e6cc87b366171b5515a9d15220db')
