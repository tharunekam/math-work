"""Build and check bounded-memory Lucas certificates for the compressed square-root menus."""
import argparse
import gzip
import hashlib
import json
import math
from pathlib import Path
import subprocess
import tempfile

def digest(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def build_factory(template, binary):
    raw=template.read_bytes()
    oid=hashlib.sha1(('blob '+str(len(raw))+'\0').encode()+raw).hexdigest()
    if oid!='35a647bb17a4816c8ae3dcd10bdbeb600fbb9e45':raise ValueError('Wrong Lucas factor factory')
    prefix=raw.decode().split('int main(int argc, char** argv)')[0]
    driver=r"""
#include <sstream>
int main(int argc,char** argv) {
    if(argc!=2)return 2;
    for(unsigned i=2;i<=cap;++i) {
        if(spf[i])continue;
        spf[i]=i;primes.push_back(i);
        if(U(i)*i<=cap)for(unsigned j=i*i;j<=cap;j+=i)if(!spf[j])spf[j]=i;
    }
    std::ifstream input(argv[1]);assert(input);
    unsigned count=0;
    for(std::string line;std::getline(input,line);) {
        std::istringstream row(line);unsigned m;row>>m;assert(row && spf[m]==m);
        certify(m);
        for(U d;row>>d;) {
            U p=U(m)*m-d;assert(d>0 && d%2==0 && p>=3);
            certify(p);++count;
        }
    }
    for(const auto& [p,c]:nodes) {
        std::cout<<p<<' '<<c.g;
        for(auto q:c.factors)std::cout<<' '<<q;
        std::cout<<'\n';
    }
    std::cerr<<count<<" prime-menu entries; "<<nodes.size()<<" Lucas nodes\n";
    return 0;
}
"""
    with tempfile.TemporaryDirectory(dir=binary.parent) as tmp:
        s=Path(tmp)/'factory.cpp';s.write_text(prefix+driver)
        subprocess.run(['g++','-O3','-std=c++17','-Wall','-Wextra','-Werror',str(s),'-o',str(binary)],check=True)

def prime_roots(lo,hi):
    sieve=bytearray(b'\1')*(hi+1);sieve[0:2]=b'\0\0'
    for q in range(2,math.isqrt(hi)+1):
        if sieve[q]:sieve[q*q::q]=b'\0'*((hi-q*q)//q+1)
    return [m for m in range(lo,hi+1) if sieve[m]]

def verify(group,cert,fs,all_shifts,possible,coverage,bases):
    known=set(bases);nodes=0
    with gzip.open(cert,'rt') as inp:
        for row in inp:
            p,g,*factors=map(int,row.split())
            assert p>97 and p not in known and all(q in known for q in factors)
            assert math.prod(factors)==p-1 and 1<g<p and pow(g,p-1,p)==1
            assert all(pow(g,(p-1)//q,p)!=1 for q in set(factors))
            known.add(p);nodes+=1
    targets=0;maximum=0;primes=0
    for m,ds in group:
        assert m in known and list(ds)==sorted(set(ds))
        count=sum(h<=2*m for h in all_shifts);mandatory=(1<<count)-1
        actual=0
        for d in ds:
            assert 0<d and d%2==0 and m*m-d in known
            if d not in coverage:
                coverage[d]=sum(1<<i for i,h in enumerate(all_shifts) if h+d in possible)
            actual|=coverage[d]
        assert actual&mandatory==mandatory
        targets+=count;maximum=max(maximum,len(ds));primes+=len(ds)
    return {'roots':len(group),'first':group[0][0],'last':group[-1][0],'targets':targets,'menu_primes':primes,'max_menu':maximum,'lucas_nodes':nodes,'certificate_sha256':digest(cert),'bytes':cert.stat().st_size}

def main():
    a=argparse.ArgumentParser()
    a.add_argument('menus',type=Path);a.add_argument('original_factory',type=Path);a.add_argument('out',type=Path);a.add_argument('--lo',type=int,default=1732051);a.add_argument('--hi',type=int,default=2000000);a.add_argument('--batch',type=int,default=512)
    args=a.parse_args();out=args.out;out.mkdir(parents=True,exist_ok=True)
    rows=[(v[0],v[1:]) for v in (list(map(int,row.split())) for row in args.menus.read_text().splitlines())]
    assert [m for m,_ in rows]==prime_roots(args.lo,args.hi)
    fs=[0,1]
    while fs[-1]<(args.hi+1)**2:fs.append(sum(fs[-2:]))
    possible={x+y*y for x in fs[2:] if x<(args.hi+1)**2 for y in fs[2:] if y<=args.hi and (x%2 or y%2)}
    shifts=sorted(s for s in possible if s<=2*args.hi);coverage={};bases=prime_roots(2,97)
    binary=out/'factory';build_factory(args.original_factory,binary)
    receipts=[]
    for pos in range(0,len(rows),args.batch):
        group=rows[pos:pos+args.batch];stem=f'roots-{group[0][0]}-{group[-1][0]}'
        cert=out/(stem+'.txt.gz');report=out/(stem+'.json')
        if not cert.exists():
            with tempfile.TemporaryDirectory(dir=out) as tmp:
                p=Path(tmp);menu=p/'input.txt'
                menu.write_text(''.join(' '.join(map(str,[m,*ds]))+'\n' for m,ds in group))
                with (p/'proof.txt').open('wb') as dest: subprocess.run([str(binary.resolve()),str(menu)],stdout=dest,check=True)
                with (p/'proof.txt').open('rb') as src,(p/'proof.gz').open('wb') as compressed:
                    with gzip.GzipFile(filename='',fileobj=compressed,mode='wb',mtime=0,compresslevel=5) as dst:
                        import shutil
                        shutil.copyfileobj(src,dst)
                (p/'proof.gz').replace(cert)
        r=verify(group,cert,fs,shifts,possible,coverage,bases)
        report.write_text(json.dumps(r,sort_keys=True)+'\n');receipts.append(r)
        print('verified',stem,r['targets'],r['menu_primes'],r['lucas_nodes'],flush=True)
    final={'menus_sha256':digest(args.menus),'roots':sum(r['roots'] for r in receipts),'targets':sum(r['targets'] for r in receipts),'menu_primes':sum(r['menu_primes'] for r in receipts),'max_menu':max(r['max_menu'] for r in receipts),'lucas_nodes_across_groups':sum(r['lucas_nodes'] for r in receipts),'groups':receipts}
    (out/'complete.json').write_text(json.dumps(final,indent=2)+'\n')
if __name__=='__main__':main()
