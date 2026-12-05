"""Check one complete original retained interval against the Git-restored base objects."""
import argparse,hashlib,json,shutil
from pathlib import Path
from bind_archived_numeric import bind
from check_compiled_sources import compile_files
from emit_direct_range import emit
from emit_projection_aggregate import layout
from replay_retained_from_git import restore_numeric
from restore_retained_verified_group_release import restore

def restore_groups(src, destination, manifest):
    import re,tarfile
    seen=set()
    for r in sorted((src/'receipts').glob('retained-*-groups.json'))+sorted((src/'receipts').glob('retained-groups-*.json')):
        data=json.loads(r.read_text())
        wanted=[name for name in data['modules'] if name in manifest['order'] and name not in seen]
        if not wanted:continue
        packet=src/'archives'/(r.stem+'.tar.xz')
        if hashlib.sha256(packet.read_bytes()).hexdigest()!=data['archive_sha256']:raise ValueError('incorrect prior group archive')
        with tarfile.open(packet,'r:xz') as z:
            for name in wanted:
                expected=manifest['source_sha256'][name+'.lean']
                if data['modules'][name]['source_sha256']!=expected:raise ValueError('prior group has a different canonical source')
                record=json.load(z.extractfile('receipts/'+name+'.checked.json'))
                if record['exit'] or record['source_sha256']!=expected or 'sorryAx' in record['stdout'] or not record['audit'].startswith('Axiom audit passed'):
                    raise ValueError('invalid prior kernel grade')
                for suffix in ['.log','.checked.json','.olean','.olean.private','.olean.server']:
                    path=('imports/' if suffix.startswith('.olean') else 'receipts/')+name+suffix
                    b=z.extractfile(path).read()
                    if hashlib.sha256(b).hexdigest()!=data['contents_sha256'][path]:raise ValueError('wrong prior object or transcript')
                    (destination/(name+suffix)).write_bytes(b)
                if hashlib.sha256((destination/(name+'.olean')).read_bytes()).hexdigest()!=record['object_sha256']:raise ValueError('wrong graded object')
                print('Restored exact prior kernel',name,expected,flush=True);seen.add(name)
    return seen

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('first',type=int);p.add_argument('work',type=Path);p.add_argument('--resume-packets',action='store_true')
    a=p.parse_args();src=Path(__file__).resolve().parent;w=a.work.resolve();w.mkdir(exist_ok=True,parents=True)
    basis=w/'base';inventory=restore(src,basis,'base')
    release=json.loads((src/'kept-six-binding-release.json').read_bytes())
    spec=next(x for x in release['numeric'] if x['first']==a.first);lo,hi=spec['first'],spec['last']
    numeric,receipt=restore_numeric(src/'archives',w,spec)
    pages={r:i for i,(roots,_) in enumerate(layout(src,12)[0]) for r in roots}
    out=w/'packet';out.mkdir(exist_ok=True);tag=f'KeptSix{lo}To{hi}';working=w/'binding';working.mkdir(exist_ok=True)
    for r in range(lo,hi+1):bind(r,(numeric/f'ProjectionLight{r}.lean').read_text(),pages[r],working)
    checked=emit(working,working,tag,list(range(lo,hi+1)),lo,hi,4)
    prior=restore_groups(src,out,checked) if a.resume_packets else set()
    compile_files(shutil.which('lean'),working,[basis],out,checked['source_sha256'],[n for n in checked['order'] if n not in prior])
    for name in checked['order']:shutil.copyfile(working/(name+'.lean'),out/(name+'.lean'))
    (out/(tag+'-manifest.json')).write_text(json.dumps(checked,indent=2)+'\n')
    (out/'verified-original-inputs.json').write_text(json.dumps({'numeric':spec,'base_compiled_sha256':inventory},indent=2)+'\n')
    print(hi-lo+1,'actual original geometric root classifications from the Git base; exit status 0',flush=True)

if __name__=='__main__':main()

