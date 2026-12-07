"""Check the four-to-three hole-isolate obstruction for every terminal profile."""
import collections, gzip, hashlib, itertools, json, subprocess, tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def run(cmd,**kw):
    return subprocess.run(list(map(str,cmd)),check=True,capture_output=True,**kw)
def main():
    with tempfile.TemporaryDirectory() as td:
        space=Path(td)
        run(['cc','-O3','-mpopcnt',ROOT/'joint-filter.c','-o',space/'filter'])
        run(['c++','-O3','-std=c++20',ROOT/'enumerate_by_rows.cpp','-o',space/'rows'])
        words=gzip.decompress((ROOT/'ordinary134.gz').read_bytes())
        assert words.count(b'\n')==4881
        selected=run([space/'filter',12,0,10],input=words)
        models=selected.stdout.splitlines()
        assert len(models)==48
        rows=run([space/'rows',12,76,space/'masks'],input=selected.stdout)
        data=(space/'masks').read_bytes();support=collections.Counter();holes=collections.Counter();seen=set()
        for line in data.splitlines():
            fields=list(map(int,line.split()))
            model=fields[0];dirs=fields[1:];assert 0<=model<48 and len(dirs)==12
            assert all(0<=x<4096 and not x>>i&1 for i,x in enumerate(dirs))
            assert all(not(dirs[i]>>j&1 and dirs[j]>>i&1)for i,j in itertools.combinations(range(12),2))
            old=models[model];hole=[]
            for k,(a,b,c) in enumerate(itertools.combinations(range(12),3)):
                f=sum(bool((dirs[i]>>j&1)and(dirs[i]>>v&1))for i,j,v in [(a,b,c),(b,a,c),(c,a,b)])
                if old[k]==49:assert not f
                elif not f:hole.append((a,b,c))
            hp=len(hole);hs=len(set(itertools.chain.from_iterable(hole)))
            assert hp<=10 and hs>=10 and tuple(fields)not in seen
            seen.add(tuple(fields));support[hs]+=1;holes[hp]+=1
        assert len(seen)>0
        linked=run(['node',ROOT/'linked.cjs'])
        result={'E134_ordinary_sha256':hashlib.sha256(words).hexdigest(),'threshold':selected.stderr.decode().strip(),
                'qualifying_ordinary_sha256':hashlib.sha256(selected.stdout).hexdigest(),
                'all_orientations':len(seen),'per_hole_count':holes,'per_hole_support':support,
                'directed_roster_sha256':hashlib.sha256(data).hexdigest(),
                'enumerator_stdout_sha256':hashlib.sha256(rows.stdout).hexdigest(),
                'projections':[json.loads(s)for s in linked.stdout.splitlines()]}
        print(json.dumps(result,indent=2))
if __name__=='__main__':main()
