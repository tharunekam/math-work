"""Seal individual completed grouped extension theorems before their larger interval is ready."""
from pathlib import Path
import argparse,hashlib,io,json,re,tarfile

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path);p.add_argument('names',nargs='+');p.add_argument('--output',required=True,type=Path)
    a=p.parse_args();inputs={};modules={};roots=[]
    for name in sorted(set(a.names)):
        m=re.fullmatch(r'KeptSix(\d+)To(\d+)Part(\d+)',name)
        if not m:raise ValueError('invalid grouped module name')
        lo,hi,index=map(int,m.groups())
        packet=a.work/f'bound-{lo}';src=packet/'source';out=packet/'objects'
        roster=json.loads((src/f'KeptSix{lo}To{hi}-manifest.json').read_bytes())
        if roster['range']!=[lo,hi] or roster['order'][index]!=name:raise ValueError('invalid old group')
        f=src/(name+'.lean');r=out/(name+'.checked.json')
        receipt=json.loads(r.read_bytes())
        if (receipt['exit']!=0 or receipt['source_sha256']!=roster['source_sha256'][f.name] or
            receipt['source_sha256']!=digest(f) or receipt['object_sha256']!=digest(out/(name+'.olean'))):
            raise ValueError('source/object/grade mismatch')
        cases=[int(x) for x in re.findall(r'^namespace Erdos132\.Coverage\.ProjectionComplete\.R(\d+)$',f.read_text(),re.M)]
        if set(cases)!=set(range(lo+4*index,min(hi+1,lo+4*index+4))) or len(cases)!=len(set(cases)):
            raise ValueError('root membership mismatch')
        for k in cases:
            if not re.search(r"'Erdos132\.Coverage\.ProjectionComplete\.R"+str(k)+r"\.classify_root' (?:depends on axioms|does not depend on any axioms)",receipt['stdout']):
                raise ValueError('missing kernel declaration '+str(k))
        if any(k in roots for k in cases):raise ValueError('overlap')
        roots.extend(cases)
        files=[('source/'+f.name,f),('receipts/'+r.name,r),('receipts/'+name+'.log',out/(name+'.log'))]+[
          ('imports/'+name+suffix,out/(name+suffix)) for suffix in ['.olean','.olean.private','.olean.server']]
        for key,file in files:inputs[key]=file
        modules[name]={'roots':cases,'source_sha256':digest(f),'object_sha256':receipt['object_sha256'],'lean':receipt['lean']}
    info={'roots':sorted(roots),'modules':modules,'contents_sha256':{n:digest(f) for n,f in sorted(inputs.items())}}
    a.output.parent.mkdir(exist_ok=True,parents=True)
    info_file=a.output.with_suffix('.json');info_file.write_text(json.dumps(info,indent=2)+'\n')
    inputs['contents.json']=info_file
    with tarfile.open(a.output,'w:xz',preset=3) as archive:
        for name,file in sorted(inputs.items()):
            b=file.read_bytes();entry=tarfile.TarInfo(name);entry.mtime=0;entry.size=len(b);archive.addfile(entry,io.BytesIO(b))
    print(len(roots),'original unconditional nine-site extension roots',digest(a.output),flush=True)

if __name__=='__main__':main()
