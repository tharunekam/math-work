import argparse, gzip, hashlib, json, subprocess, zipfile
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument('work',type=Path)
parser.add_argument('tag')
parser.add_argument('ids',type=int,nargs='+')
args=parser.parse_args()
base=Path('/dev/shm/w117-permuted')
formula=Path('/workspace/scratch/3a5d334baf73/green17-frontier6/input/inputs/formula.cnf')
roots=Path('/dev/shm/w117-local-prefix/roots.json')
digest=lambda data: hashlib.sha256(data).hexdigest()
capsule=base/(args.tag+'.zip')
entries=[]
with zipfile.ZipFile(capsule,'w',compression=zipfile.ZIP_STORED) as archive:
    for i in sorted(args.ids):
        record_file=next(args.work.glob(str(i)+'-*.json')); row=json.loads(record_file.read_bytes())
        assert row['id']==i and row['exit']==20
        source=record_file.with_name(record_file.stem+'.u16.gz')
        data=source.read_bytes()
        assert digest(data)==row['gzip_sha256']
        raw=gzip.decompress(data)
        assert digest(raw)==row['raw_sha256'] and len(raw)==2*row['replayed']['nodes']
        scratch=base/(args.tag+'-replay.u16');scratch.write_bytes(raw)
        check=subprocess.check_output(['node',str(base/'check.cjs'),str(formula),str(roots),str(i),str(scratch)],text=True)
        assert json.loads(check)==row['replayed']
        archive.writestr(source.name,data)
        archive.writestr(record_file.name,record_file.read_bytes())
        entries.append({k:row[k] for k in ('id','guard','heuristic','raw_sha256','gzip_sha256','permuted_formula_sha256','replayed')})
out={'scope':'Independent native AP-ordinal refutations of the exact indicated previously uncovered signed guards in the W02 canonical historical roster. Each unsigned-16 little-endian tape references the unchanged original table of 2279 positive rows. Geometric proofs for these guards still await ordinary Lean.','prior_union':{'count':1202,'commit':'49d8857c3121b81b8c6cd7c98a1d9674fa02c1ea'},'formula_sha256':digest(formula.read_bytes()),'roster_sha256':digest(roots.read_bytes()),'archive':capsule.name,'archive_sha256':digest(capsule.read_bytes()),'entries':entries,'total_visits':sum(e['replayed']['nodes'] for e in entries),'total_conflicts':sum(e['replayed']['conflicts'] for e in entries)}
(base/(args.tag+'.json')).write_text(json.dumps(out,indent=2)+'\n')

