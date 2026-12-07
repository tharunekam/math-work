"""Replay the complete, archived positive-AP ordinals and each original signed join."""
import argparse,gzip,hashlib,json,subprocess,tempfile
from pathlib import Path
def sha(b):return hashlib.sha256(b).hexdigest()
def strict(db,guard,hints):
    assignment=set(guard)
    for i,h in enumerate(hints):
        r=db[h-1]
        assert all(x not in assignment for x in r)
        free=[x for x in r if -x not in assignment]
        if i==len(hints)-1:assert free==[]
        else:
            assert len(free)==1
            assignment.add(free[0])
def main():
    p=argparse.ArgumentParser()
    p.add_argument('formula',type=Path);p.add_argument('roster',type=Path);p.add_argument('record',type=Path)
    a=p.parse_args();v=json.loads(a.record.read_text());root=a.record.parent
    assert sha(a.formula.read_bytes())==v['original_formula_sha256']
    assert sha(a.roster.read_bytes())==v['canonical_roster_sha256']
    roster=json.loads(a.roster.read_text());guard=roster[v['canonical_id']];assert guard==v['guard']
    db=[list(map(int,x.split()))[:-1] for x in a.formula.read_text().splitlines()[1:]]
    assert db[v['source_ap']-1]==v['original_positive_row']
    with tempfile.TemporaryDirectory() as td:
        key=Path(td)/'audit'
        subprocess.run(['c++','-O3','-std=c++17',str(Path(__file__).with_name('audit.cpp')),'-o',str(key)],check=True)
        picked=[]
        for w in v['source_choices']:
            parts=[]
            for q in w['parts']:
                raw=(root/q['name']).read_bytes()
                assert len(raw)==q['bytes'] and sha(raw)==q['sha256']
                assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==q['git']
                parts.append(raw)
            z=b''.join(parts);assert sha(z)==w['compressed_sha256']
            b=gzip.decompress(z);assert sha(b)==w['sha256'] and len(b)==2*w['counts']['nodes']
            s=guard+[-x for x in picked]+[w['positive_choice']]
            assert s==w['guard'];picked.append(w['positive_choice'])
            tape=Path(td)/'proof.u16';tape.write_bytes(b)
            report=json.loads(subprocess.check_output([str(key),str(a.formula.resolve()),str(tape),*map(str,s)]))
            assert report.pop('open')==[] and report==w['counts']
            db.append([-x for x in s])
        strict(db,guard,v['positive_rup_hints'])
    print('closed',v['canonical_id'],v['nodes'],v['conflicts'])
if __name__=='__main__':main()
