"""Generate the supplied small high-edge ordinary rosters independently from order five."""
import gzip,itertools,json,os,re,subprocess,tempfile
from pathlib import Path
R=Path(__file__).resolve().parent
def ordinary_words5():
    triples=list(itertools.combinations(range(5),3))
    bad=[sum(1<<i for i,t in enumerate(triples) if set(t)<=set(q)) for q in itertools.combinations(range(5),4)]
    legal=[m for m in range(1<<len(triples)) if all(m&f!=f for f in bad)]
    assert max(m.bit_count() for m in legal)==7
    return [''.join(str(m>>i&1) for i in range(10)) for m in legal if m.bit_count()==7]
def asraw(words):return ''.join(w+'\n' for w in words).encode()
def unique(n,raw):
    p=subprocess.run([str(R/'unique'),str(n)],input=raw,capture_output=True,check=True)
    return p.stdout
def cited():
    out={}
    for f in ['zip10.json.gz','zip11.json.gz','zip12.json.gz']:
        out.update(json.load(gzip.open(R/f,'rt')))
    return out
def main():
    roots=cited()
    limits={5:7,6:14,7:23,8:36,9:54,10:75,11:102,12:136}
    lows={6:13,7:22,8:35,9:52,10:74,11:101,12:134}
    table={};previous=asraw(ordinary_words5())
    with tempfile.TemporaryDirectory() as tmp:
        temp=Path(tmp);src=temp/'parents';out=temp/'children'
        for n in range(6,13):
            src.write_bytes(previous)
            upper=n*limits[n-1]//(n-3)
            following=b''
            for edges in range(lows[n],upper+1):
                r=subprocess.run([str(R/'enumerate'),str(n-1),str(edges),str(2**64-1),str(src),'-',str(out)],capture_output=True,text=True,check=True)
                m=re.search(r'parents=(\d+) nodes=(\d+) pruned=(\d+) links=(\d+) complete=1',r.stdout);assert m
                raw=out.read_bytes();assert raw.count(b'\n')==int(m[4])
                types=unique(n,raw);ref=asraw(roots.get(f's{n}e{edges}',[]))
                # The supplied representatives are distinct. The union adds no type,
                # and equal cardinalities then imply both directions of coverage.
                assert unique(n,ref)==ref and unique(n,ref+types)==ref
                assert ref.count(b'\n')==types.count(b'\n')
                assert bool(types)==(edges<=limits[n])
                table[f'{n},{edges}']={'parents':int(m[1]),'nodes':int(m[2]),'labelled':int(m[4]),'types':types.count(b'\n')}
                following+=ref
            previous=following
    print(json.dumps(table,indent=2))
if __name__=='__main__':main()
