"""Exercise native object retention on small prelude-only Lean sources, including all four imports."""
import argparse,hashlib,importlib.util,json,os
from pathlib import Path
import shutil,subprocess,tempfile

def load(path):
    spec=importlib.util.spec_from_file_location('w110_regression_module',path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module
def run(impl,folder):
    w=folder.resolve();formal=w/'formal';(formal/'OMAReductions').mkdir(parents=True)
    (w/'support').mkdir();(w/'support/runtime.json').write_text(json.dumps({'vars':{'LEAN_PATH':str(formal)}}))
    os.environ.setdefault('RUNNER_TEMP',str(w))
    prefix='OMAReductions/R_'+impl.SPLIT.replace('.','_')
    (formal/(prefix+'.lean')).write_text('prelude\ninductive W110ObjectFixture : Prop where\n  | intro\n')
    for i in range(1,5):
        (formal/f'W110Child{i}.lean').write_text(f'prelude\nnamespace Child{i}\ninductive Witness : Prop where\n  | intro\nend Child{i}\n')
    imports=''.join(f'import W110Child{i}\n' for i in range(1,5))
    src='prelude\n'+imports+'''namespace W110Vega13
theorem pentagonHeavy : Child1.Witness :=
  (fun (_ : Child2.Witness) (_ : Child3.Witness) (_ : Child4.Witness) => Child1.Witness.intro)
    Child2.Witness.intro Child3.Witness.intro Child4.Witness.intro
theorem parent_of_pentagonLight (_ : Child1.Witness) : Child1.Witness := pentagonHeavy
end W110Vega13
#print axioms W110Vega13.pentagonHeavy
#print axioms W110Vega13.parent_of_pentagonLight
'''
    (formal/'W110Whole.lean').write_text(src)
    records={};impl.compile_all(w,records)
    assert len(records)==6 and all(x['exit']==0 and len(x['olean_sha256'])==64 for x in records.values())
    archived=subprocess.check_output(['tar','--zstd','-tf',str(w/'heavy-verdict/heavy-objects.tar.zst')],text=True).splitlines()
    manifest=json.loads((w/'heavy-verdict/heavy-object-manifest.json').read_bytes())
    assert set(manifest['files'])==set(archived)
    assert all(hashlib.sha256((w/f).read_bytes()).hexdigest()==h for f,h in manifest['files'].items())
    assert hashlib.sha256((w/'heavy-verdict/heavy-objects.tar.zst').read_bytes()).hexdigest()==manifest['archive_sha256']
    for name in records:
        assert any(x.endswith('/'+name+'.olean') for x in archived)
    return {'scope':'compiler output-handling regression using six small, prelude-only fixture modules',
            'underlying_vega13_theorem_checked_by_this_control':False,'genuine_lean_modules':len(records),
            'distinct_object_hashes':len({x['olean_sha256'] for x in records.values()}),
            'lean':subprocess.check_output(['lean','--version'],text=True).strip(),
            'foreign_axioms_in_fixture':False,'retained_olean_files':len([n for n in archived if n.endswith('.olean')]),
            'parent_fixture_imports_all_four':True}
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('implementation',type=Path);p.add_argument('receipt',type=Path);a=p.parse_args()
    with tempfile.TemporaryDirectory() as w:r=run(load(a.implementation),Path(w))
    a.receipt.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r),flush=True)
