"""Restore W50's modular retained-root classifier from content-verified, Git-backed packets."""
import argparse,hashlib,json,os,re,shutil,tarfile,tempfile
from pathlib import Path
from zipfile import ZipFile

OBJECT=re.compile(r'[A-Z][A-Za-z0-9]*\.olean(?:\.(?:private|server))?')
BANDS=[(5359,5376),(5377,5395),(5396,5414),(5415,5433),(5434,5451),(5452,5469)]

def sha(f):
    with f.open('rb') as data:return hashlib.file_digest(data,'sha256').hexdigest()

def load_packet(folder,name,digest,temp):
    f=folder/name
    if not f.exists():
        parts=sorted(folder.glob(name+'.part-*'),key=lambda p:int(p.name.rsplit('-',1)[-1]))
        if not parts:raise FileNotFoundError(name)
        f=temp/name
        with f.open('wb') as dest:
            for part in parts:
                with part.open('rb') as src:shutil.copyfileobj(src,dest)
    if sha(f)!=digest:raise ValueError('packet digest differs: '+name)
    return f

def restore(root,out,stage):
    archives=root/'archives';receipts=root/'receipts';out.mkdir(exist_ok=True,parents=True)
    live={}
    def install(name,data,expected=None):
        if not OBJECT.fullmatch(name):raise ValueError('invalid compiled object name')
        h=hashlib.sha256(data).hexdigest()
        if expected and expected!=h:raise ValueError('object digest differs: '+name)
        if name in live and live[name]!=h:raise ValueError('producer conflict for '+name)
        live[name]=h;dest=out/name
        if dest.exists():
            if sha(dest)!=h:raise ValueError('different installed file: '+name)
            return
        with tempfile.NamedTemporaryFile(dir=out,delete=False) as temp:
            temp.write(data);f=Path(temp.name)
        try:
            try:os.link(f,dest)
            except FileExistsError:
                if sha(dest)!=h:raise
        finally:f.unlink(missing_ok=True)
    with tempfile.TemporaryDirectory(dir=out) as temp:
        temp=Path(temp)
        shared=json.loads((receipts/'retained-shared-objects-release.json').read_bytes())
        f=load_packet(archives,'retained-shared-objects.tar.xz',shared['archive_sha256'],temp)
        with tarfile.open(f,'r:xz') as z:
            manifest=json.load(z.extractfile('retained-shared-objects.json'))
            for name,record in manifest['compiled_files'].items():
                install(name,z.extractfile('imports/'+name).read(),record['sha256'])
        release=json.loads((root/'kept-six-binding-release.json').read_bytes())
        if sorted((m['first'],m['last']) for m in release['numeric'])!=BANDS:raise ValueError('wrong arithmetic release')
        for m in release['numeric']:
            lo,hi=m['first'],m['last'];name=f'retained-{lo}-{hi}-original.zip'
            f=load_packet(archives,name,m['digest'],temp)
            with ZipFile(f) as z:
                for member in z.namelist():
                    name=Path(member).name
                    if OBJECT.fullmatch(name):install(name,z.read(member))
        if stage=='base':return live
        for lo,hi in BANDS:
            tag=f'retained-{lo}-{hi}-checked-binding';record=json.loads((receipts/(tag+'.json')).read_bytes())
            if record['roots']!=hi-lo+1 or record['exit']!=0:raise ValueError('unverified bound interval')
            f=load_packet(archives,tag+'.tar.xz',record['archive_sha256'],temp)
            with tarfile.open(f,'r:xz') as z:
                for member,h in record['archived_files'].items():
                    if member.startswith('imports/'):
                        install(member.removeprefix('imports/'),z.extractfile(member).read(),h)
        if stage=='intervals':return live
        record=json.loads((receipts/'retained-111-classifier.json').read_bytes())
        f=load_packet(archives,'retained-111-classifier-kernel.tar.xz',record['archive_sha256'],temp)
        with tarfile.open(f,'r:xz') as z:
            for member,h in record['members_sha256'].items():
                if member.startswith('imports/'):install(member.removeprefix('imports/'),z.extractfile(member).read(),h)
    return live

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('output',type=Path)
    ap.add_argument('--stage',choices=['base','intervals','complete'],default='complete');ap.add_argument('--compile-test',action='store_true')
    ap.add_argument('--compiler',default=shutil.which('lean') or 'lean');args=ap.parse_args()
    root=Path(__file__).resolve().parent;out=args.output.resolve()
    checked=restore(root,out,args.stage)
    if args.compile_test:
        if args.stage!='complete':raise ValueError('the universal theorem requires all six sealed intervals')
        from check_compiled_sources import compile_files
        with tempfile.TemporaryDirectory(dir=out) as tmp:
            tmp=Path(tmp);s=tmp/'GitRestoredRetainedAudit.lean'
            s.write_text('module\npublic import RetainedSixClassification\npublic section\nnamespace Erdos132.Coverage.GitRestoredRetainedAudit\n'
              'theorem all_roots (i : Catalogue.Id) (lo : 5359 ≤ i.val) (hi : i.val ≤ 5469)\n'
              '    (six : Catalogue.sites i = 6) (live : ReducedExcluded.excluded i = false) (t : TriangleJoin.Triple) :\n'
              '    ProjectionFinish.Classified (ProjectionFinish.ambient (Catalogue.codes i) t) :=\n'
              '  RetainedSixClassification.classify i lo hi six live t\nend Erdos132.Coverage.GitRestoredRetainedAudit\n'
              '#print axioms Erdos132.Coverage.GitRestoredRetainedAudit.all_roots\n')
            compile_files(args.compiler,tmp,[out],tmp,{s.name:sha(s)},[s.stem])
            for suffix in ['.lean','.log','.checked.json']:shutil.copy2(tmp/(s.stem+suffix),out/(s.stem+suffix))
    print(len(checked),'byte-verified original compiled Lean files installed at',out,flush=True)

if __name__=='__main__':main()
