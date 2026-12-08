"""Compile and replay the exact width-36 inherited lookup authentication in Lean core."""
import argparse
import json
import os
from pathlib import Path
import shutil

import check_canonical_parents as runner


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--floor', type=int, default=2_550_000_000)
    parser.add_argument('--receipt', default='inherited-authenticator-side-receipt.json')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    build = Path('/tmp/clean/prime')
    runner.BUILD = build
    dep = 'Owner36CofactorOracle'
    name = 'Owner36InheritedAuthenticator'
    original = root / (name + '.lean')
    sha = runner.sha(original.read_bytes())
    dep_sha = runner.sha((build / (dep + '.olean')).read_bytes())
    assert sha == '4e420bba41ffc8ff898d75b7e65479129c5b3cb9f91940dacf7c370c9414a16d'
    assert dep_sha == 'a1843697bf88b07ad3c7f96c83c4f46c3c475035ebf5d3388cea062ab26e7e7d'
    env = dict(os.environ, LEAN_PATH=str(build), LEAN_NUM_THREADS='1',
               VERIFICATION_MINIMUM_AVAILABLE_BYTES=str(args.floor))
    result = {'source_sha256':sha, 'import':dep, 'import_object_sha256':dep_sha,
              'cwd':str(build), 'LEAN_PATH':str(build), 'module':name,
              'version':runner.command([str(runner.TOOL / 'lean'),'--version'],env,name+'-version')}
    shutil.copyfile(original, build / original.name)
    dest = root / args.receipt
    def persist():
        temporary = dest.with_suffix('.tmp')
        temporary.write_text(json.dumps(result,indent=2)+'\n')
        temporary.replace(dest)
    command = [str(runner.TOOL / 'lean'),'-j1','-M','4300','-DElab.async=false',
               '-DwarningAsError=true','-o',name+'.olean',original.name]
    result['compile'] = runner.command(command,env,name+'-compile')
    persist()
    if result['compile']['exit'] != 0:
        return 1
    result['object_sha256'] = runner.sha((build / (name + '.olean')).read_bytes())
    result['checker'] = runner.command([str(runner.TOOL / 'leanchecker'),name],env,name+'-check')
    persist()
    return result['checker']['exit']


if __name__=='__main__':
    raise SystemExit(main())
