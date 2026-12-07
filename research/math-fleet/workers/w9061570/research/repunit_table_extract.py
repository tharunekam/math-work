"""Extract and independently check published factors used as enumeration inputs."""
import html,json,re
from pathlib import Path
from math import prod
from sympy import isprime

def main():
    text=Path('repunit-table.html').read_text()
    rows={}
    for raw in re.findall(r'<div><a class="e" href="#N\d+".*?</div>',text):
        k=int(re.search(r'id="N(\d+)"',raw)[1])
        end=raw.rsplit(' = ',1)[1]
        end=re.sub(r'<sub>.*?</sub>','',end).split('&emsp;')[0]
        end=re.sub(r'<sup>(\d+)</sup>',r'^\1',end)
        end=html.unescape(re.sub('<[^>]+>','',end)).replace('\xad','')
        parts=end.split(' × ')
        fac={3:2}
        for f in parts:
            z=f.strip().split('^');p=int(z[0]);e=int(z[1]) if len(z)>1 else 1
            if p==1:continue
            fac[p]=fac.get(p,0)+e
        assert prod(p**e for p,e in fac.items())==10**k-1,k
        assert all(isprime(p)for p in fac)
        rows[k]=fac
    obj={'url':'https://stdkmd.net/nrr/repunit/','retrieved_utc':'2026-12-07T02:57Z','method':'Every published factorization product was recomputed exactly, each candidate primality screened; full Lucas certificates are generated separately for each used range.','factorizations':rows}
    Path('published-repunit-factorizations.json').write_text(json.dumps(obj,separators=(',',':'))+'\n');print('verified factorizations',len(rows),max(rows))
if __name__=='__main__':main()
