"""Bind the two independent ordered-restriction proof archives against pinned Mathlib."""
import argparse, hashlib, json, os, re, shutil, subprocess
from pathlib import Path
from zipfile import ZipFile
from check_compiled_sources import compile_files

def sha(path):
    with path.open('rb') as stream:return hashlib.file_digest(stream,'sha256').hexdigest()

def stage(spec,work,required):
    objects=work/'imports';objects.mkdir(parents=True,exist_ok=True);inventory={}
    for role in ['numeric','geometry']:
        if role not in spec:
            continue
        item=spec[role];destination=work/(role+'.zip')
        with destination.open('wb') as target:
            subprocess.run(['gh','api','repos/tharunekam/math-work/actions/artifacts/'+str(int(item['artifact_id']))+'/zip'],check=True,stdout=target)
        if sha(destination)!=item['archive_sha256']:raise ValueError('wrong '+role+' archive')
        with ZipFile(destination) as z:
            found=0
            for member in z.namelist():
                parts=Path(member).parts;name=parts[-1] if parts else ''
                if not re.fullmatch(r'[A-Z][A-Za-z0-9]*\.olean(?:\.(?:server|private))?',name):continue
                if role=='numeric' and (len(parts)<2 or parts[-2]!='export'):continue
                raw=z.read(member);h=hashlib.sha256(raw).hexdigest()
                if name in inventory and inventory[name]!=h:raise ValueError('conflicting ordinary module '+name)
                if name not in inventory:(objects/name).write_bytes(raw)
                inventory[name]=h;found+=1
            if not found:raise ValueError('empty '+role+' import closure')
    for n in required:
        if n not in inventory:raise ValueError('missing '+n)
    return objects,inventory

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('spec',type=Path);p.add_argument('work',type=Path);a=p.parse_args()
    root=Path(__file__).resolve().parent;spec=json.loads(a.spec.read_bytes());work=a.work.resolve();work.mkdir(exist_ok=True,parents=True)
    ordered='numeric' in spec
    required=['TenCatalogueConclusion.olean','NineCatalogueEmbedding.olean','CoverageCatalogue.olean']
    modules=['NineClassifiedDistances']
    declarations={'NineClassifiedDistances':['Erdos132.NineClassifiedDistances.'+s for s in ['few','nine','ten','nine_and_ten']]}
    if ordered:
        required.extend(['CanonicalNineInterface.olean','CanonicalComplete.olean'])
        modules.extend(['CanonicalNineVerifiedRanges','CanonicalNinePhysical'])
        declarations.update(CanonicalNineVerifiedRanges=['Erdos132.Coverage.CanonicalNineVerifiedRanges.classify'],
                            CanonicalNinePhysical=['Erdos132.Coverage.CanonicalNineVerifiedRanges.nine_and_ten'])
    objects,inventory=stage(spec,work,required)
    output=work/'verified'
    output.mkdir(exist_ok=True)
    source=root/'canonical-geometry'
    extra=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()
    indexes=[Path(x).resolve() for x in extra.split(os.pathsep) if x]
    manifest={name+'.lean':sha(source/(name+'.lean')) for name in modules}
    compile_files(shutil.which('lean'),source,[objects]+indexes,output,manifest,modules)
    grades={}
    for name in modules:
        shutil.copy2(source/(name+'.lean'),output/(name+'.lean'))
        receipt=json.loads((output/(name+'.checked.json')).read_bytes())
        if receipt['exit'] or 'sorryAx' in receipt['stdout']:
            raise ValueError('failed kernel check for '+name)
        for declaration in declarations[name]:
            if ("'"+declaration+"' depends on axioms:") not in receipt['stdout']:
                raise ValueError('missing final declaration '+declaration)
        grades[name]=receipt
    packet={'inputs':spec,'compiled_sha256':inventory,'grades':grades,'exit':0}
    if ordered:
        packet['grade']=grades['CanonicalNineVerifiedRanges']
        (output/'ordered-geometry-bind.json').write_text(json.dumps(packet,indent=2)+'\n')
        print('All ordered extension hypotheses discharged in the geometric nine-site classification; exit status 0',flush=True)
    else:
        (output/'physical-from-classification.json').write_text(json.dumps(packet,indent=2)+'\n')
    print('Nine and ten physical endpoints from the nine-site classification passed; exit status 0',flush=True)
if __name__=='__main__':main()
