"""Create the compact, independently auditable packet for the inclusive 111-root theorem."""
import argparse,hashlib,json,tarfile
from pathlib import Path
def sha(f):
    with f.open('rb') as data:return hashlib.file_digest(data,'sha256').hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('work',type=Path);a=ap.parse_args();w=a.work
    origin=w/'all-original-111';isolated=w/'all-original-111-smoke';receipt=json.loads((origin/'complete-kernel-inputs.json').read_bytes())
    if len(receipt)!=6:raise ValueError('six completed interval kernels are required')
    files={};grades={}
    for folder,src,name in [(origin,origin,'RetainedSixClassification'),(isolated,origin,'RetainedSixIsolated')]:
        grade=json.loads((folder/(name+'.checked.json')).read_bytes())
        if grade['exit']!=0 or grade['source_sha256']!=sha(src/(name+'.lean')) or grade['object_sha256']!=sha(folder/(name+'.olean')):
            raise ValueError('unexpected source/object receipt for '+name)
        if 'sorryAx' in grade['stdout'] or 'depends on axioms:' not in grade['stdout'] or not grade['audit'].startswith('Axiom audit passed'):
            raise ValueError('unclean grade for '+name)
        files['source/'+name+'.lean']=src/(name+'.lean')
        for suffix in ['.checked.json','.log']:files['receipts/'+name+suffix]=folder/(name+suffix)
        for suffix in ['.olean','.olean.private','.olean.server']:files['imports/'+name+suffix]=folder/(name+suffix)
        grades[name]=grade
    files['receipts/six-interval-kernels.json']=origin/'complete-kernel-inputs.json'
    out=w/'compact-111';out.mkdir(exist_ok=True);z=out/'retained-111-classifier-kernel.tar.xz'
    with tarfile.open(z,'w:xz',preset=4) as tf:
        for n,f in sorted(files.items()):
            e=tarfile.TarInfo(n);e.mtime=0;e.size=f.stat().st_size
            with f.open('rb') as src:tf.addfile(e,src)
    data={'statement':'Erdos132.Coverage.RetainedSixClassification.classify',
          'type':'∀ (i : Catalogue.Id), 5359 ≤ i.val → i.val ≤ 5469 → Catalogue.sites i = 6 → ReducedExcluded.excluded i = false → ∀ t : TriangleJoin.Triple, ProjectionFinish.Classified (ProjectionFinish.ambient (Catalogue.codes i) t)',
          'roots':111,'archive_sha256':sha(z),'archive_bytes':z.stat().st_size,'members_sha256':{n:sha(f) for n,f in files.items()},
          'kernel_grades':grades,'interval_object_sha256':{n:v['object_sha256'] for n,v in receipt.items()},'exit':0}
    (out/'retained-111-classifier.json').write_text(json.dumps(data,indent=2)+'\n')
    print(z.name,data['archive_sha256'],data['archive_bytes'],'bytes',flush=True)
if __name__=='__main__':main()
