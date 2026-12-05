"""Grade a lightweight public interface and retry with all six large numeric intervals absent."""
import argparse, hashlib, json, re, shutil
from pathlib import Path
from zipfile import ZipFile
from check_compiled_sources import compile_files

PUBLIC=['CoverageCatalogue','CoverageCore','CoverageRows','ProfileGraph','ProfileMask','ProfileOrbit','ProfileRules','ProjectionCell','ProjectionFinish','ProjectionTarget','ReducedExcluded','TriangleJoin','TriangleOutcomes','TriangleZip']
TARGET='RetainedSixPublicClassification'
SMOKE='RetainedSixPublicIsolated'

def digest(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def source(name,imports,target):
    return f"""module
{imports}
public section
namespace Erdos132.Coverage.{name}

theorem classify (i : Catalogue.Id) (lo : 5359 ≤ i.val) (hi : i.val ≤ 5469)
    (six : Catalogue.sites i = 6) (live : ReducedExcluded.excluded i = false)
    (t : TriangleJoin.Triple) :
    ProjectionFinish.Classified (ProjectionFinish.ambient (Catalogue.codes i) t) :=
  {target} i lo hi six live t

end Erdos132.Coverage.{name}
#print axioms Erdos132.Coverage.{name}.classify
"""

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('input',type=Path);p.add_argument('spec',type=Path);p.add_argument('output',type=Path);p.add_argument('--compiler',default=shutil.which('lean') or 'lean');a=p.parse_args()
    spec=json.loads(a.spec.read_bytes())
    if digest(a.input)!=spec['archive_sha256']:raise ValueError('incorrect universal proof archive')
    full=a.output.parent/'verified-public-inputs';src=a.output/'source';code=a.output/'imports';smoke=a.output/'isolated';receipt=a.output/'receipts'
    for f in [full,src,code,smoke,receipt]:f.mkdir(parents=True,exist_ok=True)
    with ZipFile(a.input) as z:
        inventory=json.loads(z.read('kernel-and-compiled-closure.json'))
        items=inventory['imports']
        if inventory['roots']!=list(range(5359,5470)):raise ValueError('wrong universal root interval')
        for n,h in items.items():
            if not re.fullmatch(r'[A-Z][A-Za-z0-9]*\.olean(?:\.(?:server|private))?',n):raise ValueError('invalid module filename')
            data=z.read('imports/'+n)
            if hashlib.sha256(data).hexdigest()!=h:raise ValueError('different original universal dependency')
            (full/n).write_bytes(data)
        if items['RetainedSixClassification.olean']!=inventory['grades']['RetainedSixClassification']['object_sha256']:raise ValueError('original kernel object mismatch')
    sample=src/(TARGET+'.lean');sample.write_text(source(TARGET,'public import ProjectionFinish\nimport RetainedSixClassification','RetainedSixClassification.classify'))
    compile_files(a.compiler,src,[full],code,{sample.name:digest(sample)},[TARGET])
    public={}
    for n in PUBLIC+[TARGET]:
        for ext in ['.olean','.olean.private','.olean.server']:
            k=n+ext;dst=code/k
            if n!=TARGET:shutil.copy2(full/k,dst)
            public[k]=digest(dst)
    test=src/(SMOKE+'.lean');test.write_text(source(SMOKE,'public import '+TARGET,TARGET+'.classify'))
    compile_files(a.compiler,src,[code],smoke,{test.name:digest(test)},[SMOKE])
    for out,n in [(code,TARGET),(smoke,SMOKE)]:
        g=json.loads((out/(n+'.checked.json')).read_bytes())
        if g['stdout'].strip().split('depends on axioms: ')[-1]!='[propext, Classical.choice, Quot.sound]' or g['exit'] or not g['audit'].startswith('Axiom audit passed'):raise ValueError('invalid thin grade')
        for ext in ['.log','.checked.json']:shutil.copy2(out/(n+ext),receipt/(n+ext))
    final={'roots':[5359,5469],'original':spec,'public_modules':len(public)//3,'object_sha256':public,'source_sha256':{f.name:digest(f) for f in [sample,test]},'public_statement':'Erdos132.Coverage.'+TARGET+'.classify','exit':0}
    (a.output/'public-closure.json').write_text(json.dumps(final,indent=2)+'\n')
    print('Empty-path re-import of the exact unrestricted classifier from',len(public)//3,'ordinary module interfaces passed; exit status 0',flush=True)
if __name__=='__main__':main()
