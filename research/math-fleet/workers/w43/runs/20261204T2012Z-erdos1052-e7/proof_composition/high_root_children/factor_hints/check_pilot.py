"""Check arithmetic soundness and compare ordinary kernel reduction on four real chunks."""
from datetime import datetime,timezone
import importlib.util,json,os,re,subprocess,sys
from pathlib import Path
root=Path(__file__).resolve().parent
w=next(p for p in root.parents if (p/'lean-env/environment.sh').exists())
build=w/'audit/explicit-factor-pilot';build.mkdir(exist_ok=True)
spec=importlib.util.spec_from_file_location('runner',root.parents[1]/'sharp/check_pilot.py')
runner=importlib.util.module_from_spec(spec);spec.loader.exec_module(runner)
env=dict(os.environ)
env['LEAN_PATH']=':'.join(map(str,[build,w/'audit/seven-strong-data-build',w/'audit/seven-data-split-build',w/'audit/seven-sharp-build',w/'audit/fermat-composite-build']))+':'+env['LEAN_PATH']
version=subprocess.check_output(['lean','--version'],text=True,env=env).strip()
expected={ 'FactorGuard':{'SevenHigh.FactorPilot.runCheck'}, 'FactorNoFalse':{'SevenHigh.FactorPilot.comp_false'} }
for name in ['Baseline','Factor']:
    expected[name+'Sample']={f'SevenHigh.Sample{name}.ElevenP17C{n}.checked' for n in [3161,3027,3070,3114]}
for name in ['FactorGuard','FactorNoFalse','BaselineSample','FactorSample']:
    source=root/(name+'.lean')
    out=root/(name+'.receipt.json')
    obj=build/(name+'.olean')
    if out.exists():
        prior=json.loads(out.read_text())
        if prior['status']=='PASS' and prior['command']['source_sha256']==runner.sha(source) and obj.exists() and prior['command']['olean_sha256']==runner.sha(obj):continue
        out.rename(out.with_name(name+'.prior.'+prior['completed_utc'].replace(':','-')+'.json'))
    row=runner.compile_one(source,build,env,2600,300)
    reports=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",row['stdout'])
    free=re.findall(r"'([^']+)' does not depend on any axioms",row['stdout'])
    unknown={a.strip() for _,s in reports for a in s.split(',') if a.strip() not in {'propext','Quot.sound','Classical.choice'}}
    passed=row['exit_status']==0 and not row['timed_out'] and not row['forbidden_tokens_outside_comments'] and row['source_unchanged_during_compile'] and not unknown and ({n for n,_ in reports}|set(free))==expected[name]
    receipt={'status':'PASS' if passed else 'FAIL','completed_utc':datetime.now(timezone.utc).isoformat(),'lean_version':version,'command':row,'axiom_reports':reports,'axiom_free_reports':free,'unapproved_axioms':sorted(unknown),'driver_sha256':runner.sha(Path(__file__)),'comparison_sha256':runner.sha(root/'factor_comparison.json'),'factor_source_sha256':runner.sha(root/'FactorGuard.lean'),'original_strong_data_object_sha256':runner.sha(w/'audit/seven-strong-data-build/SevenHighStrongData.olean'),'full_replacement_checker_soundness_proved':False}
    temp=out.with_suffix('.tmp')
    temp.write_text(json.dumps(receipt,indent=2)+'\n')
    temp.replace(out)
    print(name,receipt['status'],row['elapsed_seconds'],row['peak_rss_kib'],row['stdout'][-900:],row['stderr'][-300:],flush=True)
    if not passed:raise SystemExit(1)
