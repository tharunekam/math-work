from pathlib import Path
from zipfile import ZipFile
import hashlib, json, math
import verify_published as saved

ROOT = Path(__file__).parent
ARCHIVE = Path('/workspace/scratch/3d1847ee61b0/deliverables/sun-a304122-research-checkpoint-2026-12-02.zip')
# OEIS A304081 internal record: exact S, T, U fields.
S = '0,0,0,0,0,1,0,2,1,3,1,2,2,2,1,3,3,3,2,4,2,3,2,5,2,4,2,3,3,3,2,4,3,5,'
T = '1,7,4,4,3,7,2,4,3,8,4,7,4,6,3,7,3,6,4,5,3,5,4,5,2,7,3,5,4,8,4,5,3,5,'
U = '5,8,6,6,6,9,3,9,7,6,6,8,5,6,4,6,8,7,6,8,7,4'
EXPECTED = list(map(int, (S+T+U).split(',')))

def prime(p):
    return p >= 2 and all(p % d for d in range(2, math.isqrt(p)+1))

def sf(s):
    return all(s % (d*d) for d in range(2, math.isqrt(s)+1))

def independent(n):
    return [(k,m,p) for k in range(n.bit_length()+1) for m in range(n.bit_length()+1)
            if (p := n-2**k-(1+n%2)*5**m) >= 3 and p%2 and prime(p) and sf(n-p)]

rows=[]
for n,e in enumerate(EXPECTED,1):
    a=independent(n)
    b=saved.original(n,saved.sieve(math.isqrt(n)+1))['representations']
    assert set(a)=={(x['k'],x['m'],x['p']) for x in b},n
    if n>=6:
        c=saved.registered(n,saved.sieve(math.isqrt(n)+1))
        assert {(k-(n%2),m,p) for k,m,p in a}=={(x['k'],x['m'],x['p']) for x in c},n
    rows.append({'n':n,'published':e,'independent':len(a),'saved':len(b),'witnesses':a,'match':len(a)==e})
print('Exact OEIS count agreement:',sum(x['match'] for x in rows),'of',len(rows),'published terms; witness triples:',sum(x['independent'] for x in rows))
print('Mismatches:',[(x['n'],x['published'],x['independent']) for x in rows if not x['match']])
assert all(x['match'] for x in rows)
(ROOT/'published_table_audit.json').write_text(json.dumps({'source':'https://oeis.org/A304081/internal','scope':'Verification of published data only, not a new bound or a proof.','archive_sha256':hashlib.sha256(ARCHIVE.read_bytes()).hexdigest(),'rows':rows},indent=2)+'\n')
