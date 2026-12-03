"""Independently check the two standalone research modules. No OMA verdict is produced."""
import fcntl,hashlib,json,os,re,subprocess,sys,time
from pathlib import Path

root=Path(__file__).resolve().parents[2]
here=Path(__file__).resolve().parent
runtime=root/'lean-env'
mathlib=runtime/'mathlib'
cases=[
 ('terminating',root/'prize-audit/a087597-proof-review/A087597TerminatingStandalone.lean',
  '2948b3a26356a5aefae0c2e774227a2942b03ed456644876f66f852d7a20d999',
  ['A087597TerminatingHelper.digitDifference_twenty_square_ne_five_square']),
 ('period22',root/'candidate-scout/A087597Period22.lean',
  '1bfe4b50178b1e8d3afec882d677cdc84cb68ca5be2cf004d5628f50d960bea6',
  ['A087597Period22.modulus_divides_period','A087597Period22.prime_21649',
   'A087597Period22.prime_divides_period_once','A087597Period22.cyclicNumerator_nonzero'])]
allowed={'propext','Quot.sound','Classical.choice'}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def cmd(*args):
    return subprocess.check_output(args,text=True).strip()

with (runtime/'runtime.lock').open('a') as lock:
    fcntl.flock(lock.fileno(),fcntl.LOCK_EX)
    pin=cmd('git','-C',str(mathlib),'rev-parse','HEAD')
    assert pin=='0df444a360eaa60ab8c11dca51a86af692955474'
    gitsha=cmd(str(runtime/'runtime/bin/lean'),'--githash')
    assert gitsha=='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
    deps=json.loads((mathlib/'lake-manifest.json').read_text())['packages']
    package_revs={r['name']:cmd('git','-C',str(mathlib/'.lake/packages'/r['name']),'rev-parse','HEAD') for r in deps}
    assert package_revs=={r['name']:r['rev'] for r in deps}
    results=[]
    for name,source,expected,decls in cases:
        assert sha(source)==expected
        argv=[str(runtime/'run-with-mathlib.sh'),'lake','env','lean',str(source)]
        t=time.monotonic()
        p=subprocess.run(argv,capture_output=True,timeout=180)
        elapsed=round(time.monotonic()-t,3)
        assert sha(source)==expected
        stdout=here/(name+'.stdout.log')
        stderr=here/(name+'.stderr.log')
        stdout.write_bytes(p.stdout);stderr.write_bytes(p.stderr)
        assert p.returncode==0,(name,p.returncode)
        actual={}
        for decl,axioms in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$",p.stdout.decode(),re.M):
            assert decl not in actual
            actual[decl]=[a.strip() for a in axioms.split(',') if a.strip()]
            assert set(actual[decl])<=allowed
        assert set(actual)==set(decls),actual
        results.append(dict(module=name,source=source.relative_to(root).as_posix(),sha256=expected,
                            command=argv,exit_code=p.returncode,elapsed_seconds=elapsed,
                            stdout_sha256=sha(stdout),stderr_sha256=sha(stderr),axioms=actual))
        print(name,elapsed,p.stdout.decode().strip(),flush=True)
    origin=(root/'candidate-scout/statements/oeis-a087597.lean').read_bytes()
    copied=cases[0][1].read_bytes()
    snippet=lambda text:re.search(rb'(?m)^def a040115 .*?\n\n',text,re.S).group(0)[:-2]
    assert snippet(origin)==snippet(copied)
    record={'scope':'Direct Lean checks of two research helpers only','root_obligation':'oeis-a087597',
            'official_OMA_checker_invoked':False,'catalog_infinite_theorem_proved':False,
            'runtime':{'lean_version':cmd(str(runtime/'runtime/bin/lean'),'--version'),'compiler_commit':gitsha,
            'official_release_sha256':'890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235',
            'mathlib':pin,'packages':package_revs},
            'definition':{'canonical_statement_sha256':hashlib.sha256(origin).hexdigest(),
            'bytes':len(snippet(origin)),'sha256':hashlib.sha256(snippet(origin)).hexdigest(),
            'standalone_namespace':'A087597StandaloneDefinition'},
            'modules':results}
    (here/'checked.json').write_text(json.dumps(record,indent=2)+'\n')
