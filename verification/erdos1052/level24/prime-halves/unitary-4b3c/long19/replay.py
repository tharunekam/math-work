"""Compile a long-chain module and audit its public theorems against the supplied native imports."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bin', type=Path, help='directory containing lean and leanchecker')
    parser.add_argument('build', type=Path, help='scratch output directory')
    parser.add_argument('imports', type=Path, nargs='+', help='compiled Lean import directories')
    parser.add_argument('--receipt', type=Path, required=True)
    parser.add_argument('--sources', type=Path, default=Path(__file__).resolve().parent.parent, help='directory containing the source modules')
    parser.add_argument('--module', choices=['NineteenLongChains','PowerFiveChainCounts'], default='NineteenLongChains')
    args = parser.parse_args()
    bindir, build = args.bin.resolve(), args.build.resolve()
    build.mkdir(exist_ok=True, parents=True)
    env = {**os.environ, 'PATH': str(bindir)+os.pathsep+os.environ['PATH'], 'LEAN_PATH': os.pathsep.join(map(str, [build, *(p.resolve() for p in args.imports)]))}
    module = args.module
    source = args.sources.resolve() / (module+'.lean')
    data = source.read_bytes()
    (build/source.name).write_bytes(data)
    receipt={'source_sha256':sha256(data).hexdigest(), 'passed':False, 'commands':[]}

    def record():
        args.receipt.write_text(json.dumps(receipt, indent=2)+'\n',encoding='utf-8')

    def run(*args):
        argv=list(map(str,args))
        r=subprocess.run(argv,cwd=build,env=env,capture_output=True)
        row=dict(argv=argv,exit=r.returncode,stdout=r.stdout.decode(),stderr=r.stderr.decode())
        receipt['commands'].append(row);record()
        print('exit',r.returncode, *argv,flush=True)
        if r.returncode:print(row['stdout']+row['stderr'],flush=True)
        r.check_returncode()
        return row['stdout']

    lean=bindir/'lean'
    version=run(lean,'--version')
    assert 'version 4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
    run(lean,'-j1','-DwarningAsError=true','-o',module+'.olean',source.name)
    run(bindir/'leanchecker',module)
    names=[line.split()[1] for line in data.decode().splitlines() if line.startswith('theorem ')]
    (build/'Audit.lean').write_text('import '+module+'\n\n/-! Audit the long-chain theorems. -/\n'+
         ''.join('#print axioms '+module+'.'+n+'\n' for n in names))
    out=run(lean,'-j1','-DwarningAsError=true','Audit.lean')
    for n in names:
        prefix="'"+module+"."+n+"' "
        lines=[l.removeprefix(prefix) for l in out.splitlines() if l.startswith(prefix)]
        assert len(lines)==1
        if lines[0]=='does not depend on any axioms':continue
        start='depends on axioms: ['
        assert lines[0].startswith(start) and lines[0].endswith(']')
        assert set(lines[0][len(start):-1].split(', ')) <= {'propext','Classical.choice','Quot.sound'}
    receipt.update(passed=True, names=names);record()


if __name__=='__main__':
    main()
