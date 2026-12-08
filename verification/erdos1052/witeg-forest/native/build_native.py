#!/usr/bin/env python3
"""Reproduce the stock Lean 4.33.1 finite-tree evaluator and its 922 reference rows.

From any shell with the standard Lean 4.33.1 release, a C compiler, and Python 3:
    python3 verification/erdos1052/witeg-forest/native/build_native.py /tmp/witeg-rows
Pass --fast to compile the kernel-equivalent multiplying-cursor candidate enumeration.
Pass --build-only to compile and check the two reference cases without the longer replay.
The default full replay resumes from its already verified rows in the chosen work directory.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import os
import shlex
import shutil
import subprocess
import sys

MODULES = ('Lookup', 'WitegTagConsume', 'WitegTreeTraversal', 'FinalForest', 'NativeRow')

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('workdir', type=Path)
    ap.add_argument('--fast', action='store_true', help='Compile the proved-equivalent early-stopping enumerator.')
    ap.add_argument('--build-only', action='store_true')
    ap.add_argument('--stage-only', action='store_true', help='Check and copy all pinned inputs without compiling.')
    ap.add_argument('--repo', type=Path, help='Use a checkout other than the one containing this script.')
    ap.add_argument('--lean', default=os.environ.get('LEAN', 'lean'))
    ap.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    args = ap.parse_args()
    repo = (args.repo or Path(__file__).resolve().parents[4]).resolve()
    forest = repo/'verification/erdos1052/witeg-forest'
    native = forest/'native'
    reference = repo/'verification/erdos1052/witeg-six-holes/replay.json'
    pins = json.loads((native/'build.json').read_text())
    work = args.workdir.resolve()
    if work == repo or work.is_relative_to(forest):
        raise SystemExit('Choose a separate build directory.')
    (work/'native').mkdir(parents=True, exist_ok=True)
    inputs = {'Lookup.lean':forest/'Lookup.lean', 'FinalForest.lean':forest/'FinalForest.lean',
              'WitegTagConsume.lean':repo/'lemmas/WitegTagConsume.lean',
              'WitegTreeTraversal.lean':repo/'lemmas/WitegTreeTraversal.lean',
              'NativeRow.lean':native/'NativeRow.lean', 'native/driver.c':native/'driver.c',
              'replay_native.py':native/'replay_native.py', 'expected.json':reference}
    source_pins = {**pins['lean_source_sha256'], 'native/driver.c':pins['native_driver_sha256'],
                   'expected.json':pins['expected_reference_sha256']}
    for dest, src in inputs.items():
        if dest in source_pins and digest(src) != source_pins[dest]:
            raise SystemExit(f'Pinned input differs: {src}')
        shutil.copyfile(src, work/dest)
    modules = list(MODULES)
    c_pins = pins['generated_c_sha256']
    if args.fast:
        fast = forest/'fast'
        fast_pins = json.loads((fast/'build.json').read_text())
        for name in ('FastOnly.lean', 'FastEquiv.lean'):
            src = fast/name
            if digest(src) != fast_pins['source_sha256'][name]:
                raise SystemExit(f'Pinned source differs: {src}')
            shutil.copyfile(src,work/name)
        final = work/'FinalForest.lean'
        source = final.read_text()
        for old, new in [('public import Lookup', 'public import FastOnly'),
                         ('WitegFiniteAbundance.slabCandidates L c.w tags', 'WitegFastLookup.fast L c.w tags')]:
            if source.count(old) != 1:
                raise SystemExit(f'Cannot identify unique candidate enumerator source: {old}')
            source = source.replace(old, new)
        final.write_text(source)
        if digest(final) != fast_pins['source_sha256'][final.name]:
            raise SystemExit('Pinned fast evaluator source differs.')
        modules.insert(1,'FastOnly')
        c_pins = fast_pins['generated_c_sha256']
    if args.stage_only:
        print(f'Staged all pinned source and reference inputs in {work}.')
        return
    lean = shutil.which(args.lean)
    if lean is None:
        raise SystemExit(f'Cannot find {args.lean}.')
    version = subprocess.check_output([lean,'--version'],text=True).strip()
    if '4.33.1' not in version or '819816b2e0a3' not in version:
        raise SystemExit(f'Unexpected Lean toolchain: {version}')
    prefix = Path(subprocess.check_output([lean,'--print-prefix'],text=True).strip())
    include = prefix/'include'
    lib = prefix/'lib/lean'
    if not (include/'lean/lean.h').is_file():
        raise SystemExit(f'The Lean release C headers are missing at {include}.')
    env = os.environ.copy()
    env['LEAN_PATH'] = str(work) + (os.pathsep + env['LEAN_PATH'] if env.get('LEAN_PATH') else '')
    commands = []
    def run(cmd, **kwargs):
        commands.append(cmd)
        return subprocess.run(cmd, cwd=work, env=env, check=True, **kwargs)
    for name in modules:
        run([lean,'-j1','-DElab.async=false','-DwarningAsError=true','-o',name+'.olean',
             '-c','native/'+name+'.c',name+'.lean'])
        cs = work/'native'/(name+'.c')
        if digest(cs) != c_pins[name+'.c']:
            raise SystemExit(f'Generated C differs from the recorded compiler output for {name}.')
    if args.fast:
        run([lean,'-j1','-DElab.async=false','-DwarningAsError=true','-o','FastEquiv.olean','FastEquiv.lean'])
    binary = work/'native/replay-native'
    run(shlex.split(args.cc) + ['-O2','-DNDEBUG',f'-I{include}',f'-Wl,-rpath,{lib}',f'-L{lib}',
         *['native/'+name+'.c' for name in modules],'native/driver.c','-lleanshared','-o',str(binary)])
    smoke = run([str(binary)], input=pins['native_crosscheck_input'],capture_output=True,text=True)
    if smoke.stdout != pins['native_crosscheck_output']:
        raise SystemExit(f'Native reference cases differ: {smoke.stdout!r}')
    meta={'lean':version,'fast':args.fast,'argv':commands,'source_sha256':{k:digest(work/k) for k in inputs},
          'new_binary_sha256':digest(binary),'reference_cases':smoke.stdout}
    (work/'build-local.json').write_text(json.dumps(meta,indent=2)+'\n')
    print(smoke.stdout,end='',flush=True)
    if not args.build_only:
        run([sys.executable,'-u','replay_native.py'])

if __name__ == '__main__':
    main()
