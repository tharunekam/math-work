"""Archive the restored public geometry and terminal dependencies for the retained-root classifier."""
import argparse,hashlib,io,json,re,tarfile
from pathlib import Path
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('support',type=Path);ap.add_argument('release',type=Path);ap.add_argument('output',type=Path)
    a=ap.parse_args();a.output.mkdir(exist_ok=True,parents=True);inputs=json.loads(a.release.read_text())
    obj={}
    for f in sorted(a.support.iterdir()):
        if re.fullmatch(r'[A-Z][A-Za-z0-9]*\.olean(?:\.(?:private|server))?',f.name):obj[f.name]=f
    roots=sorted(n[:-6] for n in obj if n.endswith('.olean'))
    if len(inputs['support'])!=21 or not set(inputs['required_pages'])<=set(roots) or not {'ProjectionDirectRange','JoinRootSupport'}<=set(roots):
        raise ValueError('missing verified geometric dependency')
    for module in roots:
        if not {module+'.olean',module+'.olean.private',module+'.olean.server'}<=set(obj):
            raise ValueError('missing object facet: '+module)
    receipt={'sources_sha256':'b964e00fbc8caede44927d4860e6dd264eca907c5293019d0b71452d72a23ab7',
        'source_archive':'original-retained-support.tar.xz','public_modules':roots,'required_original_pages':inputs['required_pages'],
        'compiled_input_artifacts':inputs['support'],'compiled_files':{n:{'sha256':sha(f),'bytes':f.stat().st_size} for n,f in obj.items()}}
    p=a.output/'retained-shared-objects.json';p.write_text(json.dumps(receipt,indent=2)+'\n')
    files={'retained-shared-objects.json':p,**{'imports/'+n:f for n,f in obj.items()}}
    z=a.output/'retained-shared-objects.tar.xz'
    with tarfile.open(z,'w:xz',preset=2) as tf:
        for n,f in sorted(files.items()):
            info=tarfile.TarInfo(n);info.mtime=0;info.size=f.stat().st_size
            with f.open('rb') as src:tf.addfile(info,src)
    print(len(roots),'verified original modules;',len(obj),'compiled files;',sha(z),z.stat().st_size,flush=True)
if __name__=='__main__':main()
