"""Continue the missing original AP choices. Sources already replayed in the earlier run are read back in full."""
from pathlib import Path
import gzip
import hashlib
import io
import json
import shutil
import subprocess
import sys
import zipfile
from continue_existing import digest, make_formula, strict

def gzip_file(src, dst):
    with src.open('rb') as raw, dst.open('wb') as out:
        with gzip.GzipFile(filename='', mode='wb', fileobj=out, compresslevel=3, mtime=0) as packed:
            shutil.copyfileobj(raw, packed)

def run():
    kernel, roster, plan, archive, dest = map(Path, sys.argv[1:6])
    lane = int(sys.argv[6])
    settings = json.loads(plan.read_text())
    request = settings['lanes'][str(lane)]
    expected = settings['missing_per_case']
    provider = request['provider']
    assert archive.stat().st_size == provider['bytes']
    assert digest(archive) == provider['digest'].split(':')[1]
    assert digest(roster) == '31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612'
    gs = json.loads(roster.read_text())
    dest.mkdir(parents=True, exist_ok=True)
    temp = dest.parent
    formula = temp / 'original.cnf'
    original = make_formula(formula)
    fhash = digest(formula)
    resume, audit = temp / 'resume', temp / 'audit'
    subprocess.run(['cc','-O3','-mpopcnt','-std=c11',str(kernel/'resume.c'),'-o',str(resume)],check=True)
    subprocess.run(['c++','-O3','-std=c++17',str(kernel/'audit.cpp'),'-o',str(audit)],check=True)
    empty = temp / 'empty.u16'
    empty.write_bytes(b'')

    def replay(seed, src):
        result = json.loads(subprocess.check_output([str(audit),str(formula),str(src),*map(str,seed)]))
        assert result['nodes'] * 2 == src.stat().st_size
        return result

    with zipfile.ZipFile(archive) as outer:
        for req in request['cases']:
            case = req['id']
            folder = dest / str(case)
            folder.mkdir(exist_ok=True)
            members = [n for n in outer.namelist() if n.split('/')[-1] == str(case)+'.partial.zip']
            assert len(members) == 1
            nested = outer.read(members[0])
            assert len(nested)==req['bytes'] and hashlib.sha256(nested).hexdigest()==req['sha256']
            kept, missing = [], []
            with zipfile.ZipFile(io.BytesIO(nested)) as old:
                s = json.loads(old.read('summary.json'))
                guard, order = gs[case], s['order']
                assert s['id']==case and s['guard']==guard and not s['complete'] and s['source_sha256']==fhash
                assert len(order)==len(set(order))==req['total_children']==len(s['children'])
                assert all(cell in original[s['source_row']-1] for cell in order)
                seeds = [guard + [-v for v in order[:i]] + [v] for i,v in enumerate(order)]
                strict(original+[[-v for v in q] for q in seeds],guard,s['join'])
                for child, pick, seed in zip(s['children'],order,seeds):
                    assert child['pick']==pick and child['seed']==seed
                    if child['status']!='source_replayed':
                        assert str(pick)+'.u16.gz' not in old.namelist()
                        missing.append((pick,seed));continue
                    compressed=old.read(str(pick)+'.u16.gz')
                    assert hashlib.sha256(compressed).hexdigest()==child['gzip_sha256']
                    member=temp/'previous-member.u16'
                    member.write_bytes(gzip.decompress(compressed))
                    assert digest(member)==child['raw_sha256']
                    a=replay(seed,member)
                    assert not a['open'] and a['nodes']==child['replay']['nodes']
                    kept.append({'pick':pick,'guard':seed,'words':a['nodes'],'sha256':child['raw_sha256']})
                    member.unlink()
            assert len(missing)==expected==req['total_children']-req['verified_children'] and len(kept)==req['verified_children']
            receipt={'id':case,'guard':guard,'source_sha256':fhash,'previous_source_run':47711249187,
                     'prior_archive':provider,'prior_member':req,'prior_siblings':kept,'order':order,
                     'source_row':s['source_row'],'strict_positive_join':s['join'],'fresh':[],'complete':False}
            (folder/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
            for pick,seed in missing:
                previous=empty
                steps=[]
                for seq,cap in enumerate([3500000,8500000,22000000]):
                    raw=temp/f'{case}-{pick}-{seq}.u16'
                    result=subprocess.run([str(resume),str(formula),str(previous),str(raw),str(cap),*map(str,seed)],capture_output=True,text=True)
                    assert result.returncode in (0,20),(result.stdout,result.stderr)
                    with previous.open('rb') as p,raw.open('rb') as q:
                        for part in iter(lambda:p.read(1<<20),b''):assert part==q.read(len(part))
                    steps.append({'budget':cap,'preserved_prefix_sha256':digest(previous),'raw_sha256':digest(raw),'exit':result.returncode,'stdout':result.stdout})
                    if previous!=empty:previous.unlink()
                    previous=raw
                    if result.returncode==20:break
                a=replay(seed,previous)
                assert (not a['open'])==(result.returncode==20)
                tar=folder/(str(pick)+'.u16.gz')
                gzip_file(previous,tar)
                fresh={'pick':pick,'guard':seed,'raw_sha256':digest(previous),'gzip_sha256':digest(tar),'gzip_bytes':tar.stat().st_size,
                       'replay':a,'complete':not a['open'],'preserved_search':steps}
                previous.unlink()
                receipt['fresh'].append(fresh)
                receipt['complete']=len(receipt['fresh'])==expected and all(x['complete'] for x in receipt['fresh'])
                (folder/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
                print('W117_PRIOR_RESIDUAL',json.dumps({'id':case,'pick':pick,'child_complete':fresh['complete'],'nodes':a['nodes'],'open':len(a['open']),
                    'raw_sha256':fresh['raw_sha256'],'parent_complete':receipt['complete'],'receipt_sha256':digest(folder/'receipt.json')}),flush=True)
if __name__=='__main__':
    run()
