"""Seal a previously hashed, Git-restored universal classification and both Lean grades."""
import argparse, base64, hashlib, io, json, re, tarfile
from pathlib import Path
from zipfile import ZipFile

BANDS=[(5359,5376),(5377,5395),(5396,5414),(5415,5433),(5434,5451),(5452,5469)]
EXPECTED={'RetainedSixClassification':'acbc3890959a2d19766b64cb4519c3d2f07e67aeb5b1783b435ead3cce29d5d1','RetainedSixIsolated':'0a6c1f85b343caf152a7e79d3d05b8ef6f59ef09f0f34798b4984eeb2901f283'}
AXIOMS='[propext, Classical.choice, Quot.sound]'
def sha(data):return hashlib.sha256(data).hexdigest()
def git_blob(data):return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input',type=Path);ap.add_argument('spec',type=Path);ap.add_argument('output',type=Path)
    ap.add_argument('--emit-compact',action='store_true')
    a=ap.parse_args();root=Path(__file__).resolve().parent;spec=json.loads(a.spec.read_bytes());a.output.mkdir(exist_ok=True,parents=True)
    raw=a.input.read_bytes()
    if sha(raw)!=spec['archive_sha256']:raise ValueError('wrong complete ARM ZIP')
    parts={};grades={};six={}
    with ZipFile(io.BytesIO(raw)) as z:
        inventory=json.loads(z.read('kernel-and-compiled-closure.json'))
        if inventory['roots']!=list(range(5359,5470)):raise ValueError('incomplete numeric root interval')
        for name,h in inventory['imports'].items():
            if not re.fullmatch(r'[A-Z][A-Za-z0-9]*\.olean(?:\.(private|server))?',name) or sha(z.read('imports/'+name))!=h:raise ValueError('bad compiled object '+name)
        for name,h in EXPECTED.items():
            f=z.read('source/'+name+'.lean');grade=z.read('imports/'+name+'.checked.json');g=json.loads(grade)
            if g!=inventory['grades'][name] or g['exit'] or g['source_sha256']!=h or sha(f)!=h:raise ValueError('source or grade mismatch')
            stmt='Erdos132.Coverage.'+name+('.classify' if name=='RetainedSixClassification' else '.checked')
            if g['stdout'].strip()!="'"+stmt+"' depends on axioms: "+AXIOMS or not g['audit'].startswith('Axiom audit passed'):raise ValueError('unexpected axiom report')
            for ext in ['.olean','.olean.server','.olean.private']:parts['imports/'+name+ext]=z.read('imports/'+name+ext)
            if sha(parts['imports/'+name+'.olean'])!=g['object_sha256']:raise ValueError('grade/object mismatch')
            parts['source/'+name+'.lean']=f;parts['receipts/'+name+'.checked.json']=grade;parts['receipts/'+name+'.log']=g['stdout'].encode();grades[name]=g
        for lo,hi in BANDS:
            name=f'KeptSix{lo}To{hi}Interval';tag=f'retained-{lo}-{hi}-checked-binding'
            receipt=json.loads((root/'receipts'/(tag+'.json')).read_bytes());packet=(root/'archives'/(tag+'.tar.xz')).read_bytes()
            if sha(packet)!=receipt['archive_sha256'] or receipt['roots']!=hi-lo+1:raise ValueError('unverified interval package')
            with tarfile.open(fileobj=io.BytesIO(packet),mode='r:xz') as tf:
                data=tf.extractfile('receipts/'+name+'.checked.json').read()
                if sha(data)!=receipt['archived_files']['receipts/'+name+'.checked.json']:raise ValueError('interval receipt mismatch')
                record=json.loads(data)
                if record['exit'] or record['object_sha256']!=inventory['imports'][name+'.olean']:raise ValueError('unrelated interval producer')
                six[name]=record
    parts['receipts/six-interval-kernels.json']=(json.dumps(six,indent=2)+'\n').encode()
    out=a.output/'retained-111-classifier-kernel.tar.xz'
    with tarfile.open(out,'w:xz',preset=4) as tf:
        for n,val in sorted(parts.items()):
            e=tarfile.TarInfo(n);e.mtime=0;e.size=len(val);tf.addfile(e,io.BytesIO(val))
    compressed=out.read_bytes()
    record={'statement':'Erdos132.Coverage.RetainedSixClassification.classify','type':'∀ (i : Catalogue.Id), 5359 ≤ i.val → i.val ≤ 5469 → Catalogue.sites i = 6 → ReducedExcluded.excluded i = false → ∀ t : TriangleJoin.Triple, ProjectionFinish.Classified (ProjectionFinish.ambient (Catalogue.codes i) t)','roots':111,'archive_sha256':sha(compressed),'archive_bytes':len(compressed),'members_sha256':{name:sha(data) for name,data in parts.items()},'kernel_grades':grades,'interval_object_sha256':{n:v['object_sha256'] for n,v in six.items()},'complete_hosted_imports':spec,'objects_checked':len(inventory['imports']),'exit':0}
    rec=(json.dumps(record,indent=2)+'\n').encode()
    (a.output/'retained-111-classifier.json').write_bytes(rec)
    for n,g in grades.items():print(g['stdout'],end='')
    if a.emit_compact:
        for tag,data in [('TAR',compressed),('JSON',rec)]:
            print('W50-BLOB',tag,len(data),sha(data),git_blob(data))
            encoded=base64.b64encode(data).decode()
            for k in range(0,len(encoded),2000):print('W50-CONTENT',tag,k//2000,encoded[k:k+2000])
    print('Complete hosted universal classifier and exact isolated proof verified; exit status 0',flush=True)
if __name__=='__main__':main()
