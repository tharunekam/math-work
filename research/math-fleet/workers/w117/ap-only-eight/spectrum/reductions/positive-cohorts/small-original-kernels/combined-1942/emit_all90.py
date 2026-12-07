"""Emit one upstream LRAT refutation certifying the conjunction of 90 finite consequences."""
import sys, json, hashlib
from pathlib import Path
def parse(data):
    assert data[:5] == b'W17R\x01'
    pos=5
    def u():
        nonlocal pos
        n=0
        for k in range(0,35,7):
            b=data[pos];pos+=1;n|=(b&127)<<k
            if b<128:return n
        raise ValueError('large integer')
    def s():
        n=u()
        return n//2 if n%2==0 else -(n+1)//2
    assert u()==1 and u()==0
    for _ in range(u()):
        row=[s() for _ in range(u())];h=[];p=0
        for _ in range(u()):
            p+=s();h.append(p)
        yield row,h
    assert pos==len(data)
def geometry():
    db=[]
    for n,sgn in [(2,-1),(16,1)]:
        for d in range(1,277//n+1):
            for a in range(1,279-n*d):
                db.append([sgn*(a+t*d) for t in range(n+1)])
    db.extend([[-(279-2*d),-(279-d)] for d in range(1,140)])
    return db+[[-278],[-277],list(range(262,277))]
def sign(l):return " ".join(map(str,l))
def dimacs(d,n):return ("p cnf %d %d\n"%(n,len(d))+"".join(sign(c)+" 0\n" for c in d)).encode()
def main():
    proofs=Path(sys.argv[1]);roster=Path(sys.argv[2]).read_bytes();out=Path(sys.argv[3]);out.mkdir(parents=True,exist_ok=True)
    assert hashlib.sha256(roster).hexdigest()=="31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612"
    G=json.loads(roster); manifest=json.loads((proofs/"consequences.json").read_text())
    D=geometry();expected="0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
    assert hashlib.sha256(dimacs(D,278)).hexdigest()==expected
    E=manifest['external'];goals=manifest['goals'];D += [[-x for x in G[i]] for i in E]; base=len(D)
    assert base==21602+1206 and len(goals)==90
    occ=[];selectors=[]
    for g,z in enumerate(goals):
        b=279+g;selectors.append(b);row=[]
        for lit in z['row']:
            D.append([-b,-lit]);row.append(len(D))
        occ.append(row)
    D.append(selectors);old=len(D);cnf=dimacs(D,278+len(goals))
    (out/'all90.cnf').write_bytes(cnf)
    def shift(h):return h if h<=base else h+old-base
    n=old;counts=0
    with (out/'all90.lrat').open('w') as f:
        def write(r,hs):
            nonlocal n
            n+=1;f.write(str(n)+" "+(sign(r)+" " if r else "")+"0 "+sign(hs)+" 0\n")
        for part in manifest['parts']:
            d=(proofs/part['name']).read_bytes();assert len(d)==part['bytes']
            assert hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest()==part['git_blob']
            for r,hs in parse(d):
                write(r,[shift(h) for h in hs]);counts+=1
        assert counts==manifest['stats']['actions']
        units=[]
        for i,g in enumerate(goals):
            write([-selectors[i]],occ[i]+[shift(g['consequence'])]);units.append(n)
        write([],units+[old])
    result={'scope':'all ninety historical consequences conditional on the 1206 signed external premises','original_source_sha256':expected,'conditional_dimacs_sha256':hashlib.sha256(cnf).hexdigest(),'positive_lrat_sha256':hashlib.sha256((out/'all90.lrat').read_bytes()).hexdigest(),'rows':old,'total_additions':n-old,'last_empty':n,'goals':len(goals),'remaining_original_guards':249}
    (out/'generated.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
if __name__=="__main__":main()
