"""Compile disjoint portions of the exact real-weight bound on four colors."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

SOURCE_SHA = 'c47f708e01faae00c333e955817ac43d9a2e63b38aa95559368369b349cec64c'
LEAN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
FORMAL = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
PARTS = 12
GATE = {'FourColorScore','FourColorMonotone','FourColorCoverage','FourColorCase0000',
        'FourColorCase0321','FourColorCase1059','FourColorInterval255'}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def materialize(archive, workspace):
    packet=archive.read_bytes()
    assert digest(packet)==SOURCE_SHA
    raw=subprocess.check_output(['zstd','-dq','--stdout'],input=packet)
    sources={}
    with tarfile.open(fileobj=io.BytesIO(raw)) as tf:
        for item in tf:
            if item.isdir():continue
            name=item.name.removeprefix('./')
            assert item.isfile() and (name=='source-index.json' or re.fullmatch(r'FleetHelpers/FourColor\w+\.lean',name))
            assert name not in sources
            sources[name]=tf.extractfile(item).read()
    rows=json.loads(sources.pop('source-index.json'))
    index={m:(h,dep) for m,h,dep in rows}
    assert len(index)==len(rows)==len(sources)==1733
    for m,(h,ds) in index.items():
        name=f'FleetHelpers/{m}.lean';source=sources[name]
        assert digest(source)==h
        assert re.findall(rb'^import FleetHelpers\.(\w+)',source,re.M)==[x.encode() for x in ds]
        assert set(ds)<=index.keys()
        assert not re.search(rb'\b(sorry|admit|axiom|native_decide)\b',source)
        path=workspace/name;path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(source)
    return index

def assignment(index):
    cases=sorted(m for m in index if m.startswith('FourColorCase') and m not in GATE)
    assert len(cases)==1215
    ownership={'gate':GATE}
    ownership.update({f'part{s}':set(cases[s::PARTS]) for s in range(PARTS)})
    owned=set.union(*ownership.values())
    ownership['final']=set(index)-owned
    assert sum(len(x) for x in ownership.values())==len(index)
    for label,modules in ownership.items():
        imported=set() if label=='gate' else GATE if label.startswith('part') else owned
        assert all(set(index[m][1]) <= modules|imported for m in modules)
    return ownership

def run():
    ap=argparse.ArgumentParser();ap.add_argument('phase');ap.add_argument('packet',type=Path)
    ap.add_argument('work',type=Path);ap.add_argument('--formal',type=Path);ap.add_argument('--out',type=Path)
    ap.add_argument('--inputs',type=Path,nargs='*',default=[]);a=ap.parse_args()
    work=a.work.resolve();work.mkdir(parents=True,exist_ok=True)
    index=materialize(a.packet,work);groups=assignment(index)
    if a.phase=='plan':
        print(json.dumps({k:len(v) for k,v in groups.items()}));return
    assert a.phase in groups
    formal=a.formal.resolve();out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
    def githead(directory):return subprocess.check_output(['git','-C',str(directory),'rev-parse','HEAD'],text=True).strip()
    assert githead(formal)==FORMAL and githead(formal/'.lake/packages/mathlib')==MATHLIB
    version=subprocess.check_output(['lean','--version'],text=True).strip();assert LEAN in version
    paths=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip()
    paths=os.pathsep.join(str((formal/entry).resolve()) for entry in paths.split(os.pathsep) if entry)
    lib=work/'compiled';(lib/'FleetHelpers').mkdir(parents=True,exist_ok=True)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(lib),paths]))
    known=set();loaded=set()
    for directory in a.inputs:
        doc=json.loads((directory/'proofs.json').read_bytes());label=doc['phase']
        assert label in groups and label not in loaded and label!=a.phase
        assert doc['version']==version and doc['source_archive']==SOURCE_SHA
        assert doc['worker_commit']==os.environ['GITHUB_SHA'] and doc['run_id']==os.environ['GITHUB_RUN_ID']
        assert set(doc['oleans'])==groups[label] and doc['audit_exit']==0
        loaded.add(label)
        for m,h in doc['oleans'].items():
            data=(directory/'oleans'/f'{m}.olean').read_bytes();assert digest(data)==h
            assert m not in known
            (lib/'FleetHelpers'/f'{m}.olean').write_bytes(data);known.add(m)
    expected=set() if a.phase=='gate' else {'gate'} if a.phase.startswith('part') else set(groups)-{'final'}
    assert loaded==expected
    selected=groups[a.phase];ordered=[];visiting=set()
    def visit(m):
        if m in known or m in ordered:return
        assert m in selected and m not in visiting
        visiting.add(m)
        for d in index[m][1]:visit(d)
        ordered.append(m);visiting.remove(m)
    for m in sorted(selected):visit(m)
    assert set(ordered)==selected
    ol=out/'oleans';ol.mkdir(exist_ok=True);hashes={}
    def invoke(label,argv):
        proc=subprocess.run(argv,cwd=work,env=env,capture_output=True,timeout=600)
        for ext,value in [('stdout',proc.stdout),('stderr',proc.stderr),('command.json',json.dumps(argv).encode()),('exit',str(proc.returncode).encode())]:
            (out/(label+'.'+ext)).write_bytes(value)
        if proc.returncode:raise RuntimeError(label+': '+(proc.stdout+proc.stderr).decode(errors='replace')[-4000:])
        return proc.stdout
    for m in ordered:
        compiled=lib/'FleetHelpers'/f'{m}.olean'
        invoke(m,['lean','-j1','-DElab.async=false','-DwarningAsError=true','--json','-o',str(compiled),'FleetHelpers/'+m+'.lean'])
        data=compiled.read_bytes();hashes[m]=digest(data);(ol/(m+'.olean')).write_bytes(data)
    exports=[]
    if a.phase=='final':
        exports=['FleetHelpers.FourColorTheorem.upper','FleetHelpers.FourColorTheorem.attained']
    else:
        exports=['FleetHelpers.'+m+'.bound' for m in ordered if m.startswith('FourColorCase')]
        if a.phase=='gate':exports+=['FleetHelpers.FourColorScore.subset_bound','FleetHelpers.FourColorCoverage.from_block']
    audit=work/'FourColorAudit.lean'
    audit.write_text(''.join('import FleetHelpers.'+m+'\n' for m in ordered)+''.join('#print axioms '+n+'\n' for n in exports))
    answer=invoke('audit',['lean','-j1','-DwarningAsError=true','--json',audit.name])
    info={v['pos']['line']:v['data'].strip() for line in answer.splitlines() if (v:=json.loads(line)).get('severity')=='information'}
    for line,name in enumerate(exports,len(ordered)+1):
        msg=info[line]
        if msg==f"'{name}' does not depend on any axioms":continue
        hit=re.fullmatch(re.escape("'"+name+"' depends on axioms: ")+r'\[([^\]]*)\]',msg)
        assert hit and set(hit[1].split(', '))<={'propext','Classical.choice','Quot.sound'}
    doc={'phase':a.phase,'version':version,'mathlib':MATHLIB,'source_archive':SOURCE_SHA,'oleans':hashes,
         'worker_commit':os.environ['GITHUB_SHA'],'run_id':os.environ['GITHUB_RUN_ID'],'exports':exports,'audit_exit':0}
    (out/'proofs.json').write_text(json.dumps(doc,sort_keys=True,separators=(',',':')))

if __name__=='__main__':run()
