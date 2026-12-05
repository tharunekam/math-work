"""Verify and seal one hosted Git-restored interval, retaining all six independent kernel receipts."""
import argparse,hashlib,io,json,re,tarfile
from pathlib import Path
from zipfile import ZipFile

def digest(data):return hashlib.sha256(data).hexdigest()
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('archive',type=Path);p.add_argument('meta',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--install',type=Path);a=p.parse_args()
    m=json.loads(a.meta.read_text());lo,hi=m['first'],m['last'];prefix=f'KeptSix{lo}To{hi}';tag=f'retained-{lo}-{hi}-checked-binding'
    if digest(a.archive.read_bytes())!=m['artifact_sha256']:raise ValueError('wrong ARM artifact archive')
    with ZipFile(a.archive) as z:
        src=z.read(prefix+'-manifest.json');plan=json.loads(src)
        if plan['roots']!=list(range(lo,hi+1)) or plan['order'][-1]!=prefix+'Interval':raise ValueError('incomplete root interval')
        kernels={};parts={'bound-source-manifest.json':src,'receipts/hosted-complete-kernel.log':z.read('actual-kernel.log'),
            'provenance/verified-original-inputs.json':z.read('verified-original-inputs.json')}
        exact=json.loads(parts['provenance/verified-original-inputs.json'])
        if exact['numeric']['digest']!=m['numeric']['digest']:raise ValueError('wrong original arithmetic input')
        if len(exact['base_compiled_sha256'])!=1914:raise ValueError('unexpected original object base')
        for module in plan['order']:
            source=z.read(module+'.lean');raw=z.read(module+'.log');grade=z.read(module+'.checked.json');g=json.loads(grade)
            if g['exit'] or g['source_sha256']!=digest(source) or plan['source_sha256'][module+'.lean']!=digest(source):raise ValueError('source mismatch')
            if g['stdout'].encode()!=raw or not g['audit'].startswith('Axiom audit passed') or 'sorryAx' in g['stdout']:raise ValueError('wrong raw kernel or axioms')
            allowed={'propext','Classical.choice','Quot.sound'}
            for match in re.finditer(r'depends on axioms: \[([^\]]*)\]',g['stdout']):
                if {x.strip() for x in match[1].split(',') if x.strip()}-allowed:raise ValueError('extra axiom')
            for ext in ['.olean','.olean.private','.olean.server']:
                val=z.read(module+ext)
                if ext=='.olean' and digest(val)!=g['object_sha256']:raise ValueError('primary object differs')
                parts['imports/'+module+ext]=val
            parts['source/'+module+'.lean']=source;parts['receipts/'+module+'.log']=raw;parts['receipts/'+module+'.checked.json']=grade
            kernels[module]={'source_sha256':digest(source),'object_sha256':g['object_sha256'],'axioms':g['stdout'].splitlines()}
        statement='Erdos132.Coverage.'+prefix+'.classify'
        if not any(statement+"' depends on axioms:" in l for l in kernels[plan['order'][-1]]['axioms']):raise ValueError('final interval grade missing')
    a.output.mkdir(exist_ok=True,parents=True);archive=a.output/(tag+'.tar.xz')
    with tarfile.open(archive,'w:xz',preset=3) as tf:
        for name,val in sorted(parts.items()):
            e=tarfile.TarInfo(name);e.mtime=0;e.size=len(val);tf.addfile(e,io.BytesIO(val))
    rec={**m,'first':lo,'last':hi,'roots':hi-lo+1,'original_artifact_sha256':m['numeric']['digest'],
       'statement':statement,'modules':kernels,'archive_sha256':digest(archive.read_bytes()),'archive_bytes':archive.stat().st_size,
       'archived_files':{n:digest(v) for n,v in parts.items()},'exit':0}
    (a.output/(tag+'.json')).write_text(json.dumps(rec,indent=2)+'\n')
    if a.install:
        parent=a.install/f'bound-{lo}'
        for folder in [parent/'source',parent/'objects']:folder.mkdir(exist_ok=True,parents=True)
        for name,val in parts.items():
            leaf=Path(name).name
            if name.startswith('source/'):(parent/'source'/leaf).write_bytes(val)
            elif name.startswith(('imports/','receipts/')):(parent/'objects'/leaf).write_bytes(val)
        (parent/'source'/(prefix+'-manifest.json')).write_bytes(src)
    print(statement,rec['roots'],'verified',rec['archive_sha256'],flush=True)
if __name__=='__main__':main()
