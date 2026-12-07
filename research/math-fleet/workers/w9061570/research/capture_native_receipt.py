"""Capture a clean native Lean check, local dependency hashes and axiom audit."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess


def git_hash(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()


def local_dependencies(source, visited=None):
    visited = set() if visited is None else visited
    result = {}
    for module in re.findall(r'^import ([A-Za-z_][A-Za-z_0-9.]*)$', source, re.MULTILINE):
        path = Path(module.replace('.', '/')+'.lean')
        if module in visited or not path.exists():
            continue
        visited.add(module)
        object_path = path.with_suffix('.olean')
        data = path.read_bytes()
        row = {'source_git': git_hash(data),
               'olean_sha256': hashlib.sha256(object_path.read_bytes()).hexdigest()}
        receipt = path.with_name(path.stem+'-receipt.json')
        if receipt.exists():
            previous = json.loads(receipt.read_text())
            assert row['source_git'] == previous['source_git'], module+' source changed'
            assert row['olean_sha256'] == previous['olean_sha256'], module+' object changed'
        result[module] = row
        result.update(local_dependencies(data.decode(), visited))
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('module')
    parser.add_argument('base')
    parser.add_argument('declarations', nargs='+')
    parser.add_argument('--lean', default='../../w9061560/native-lean/runtime/bin/lean')
    parser.add_argument('--import-audit', action='store_true')
    parser.add_argument('--memory', type=int)
    args = parser.parse_args()
    assert args.module.isidentifier()
    assert all(name.isidentifier() for name in args.declarations)
    module = args.module
    source = Path(module+'.lean')
    compiled = Path(module+'.olean')
    original = source.read_bytes()
    dependencies = local_dependencies(original.decode())
    environment = os.environ.copy()
    if args.import_audit:
        environment['LEAN_PATH'] = str(Path.cwd())+os.pathsep+environment.get('LEAN_PATH', '')
    limit = [] if args.memory is None else [f'-M{args.memory}']
    command = [args.lean]+limit+['-j', '1', '-DautoImplicit=false', '-o', str(compiled), str(source)]
    checked = subprocess.run(command, capture_output=True, env=environment)
    stdout = (checked.stdout+checked.stderr).decode()
    if checked.returncode != 0 or stdout:
        failure = dict(source=source.name, source_git=git_hash(original), command=command,
                       status=checked.returncode, stdout_stderr=stdout,
                       maximum_child_resident_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
        Path(module+'-failure.json').write_text(json.dumps(failure, indent=2)+'\n')
        raise RuntimeError(json.dumps(failure))
    assert source.read_bytes() == original
    assert local_dependencies(original.decode()) == dependencies
    names = ['OeisA67599Research.'+name for name in args.declarations]
    guard = ''.join('#print axioms '+name+'\n' for name in names)
    audit = Path(module+'Audit.lean')
    audit_source = 'prelude\nimport '+module+'\n' if args.import_audit else original.decode()+'\n'
    audit.write_text(audit_source+guard)
    guard_command = [args.lean]+limit+['-j', '1', '-DautoImplicit=false', str(audit)]
    checked_guard = subprocess.run(guard_command, capture_output=True, env=environment)
    guard_stdout = checked_guard.stdout.decode()
    assert checked_guard.returncode == 0 and not checked_guard.stderr, checked_guard.stderr
    assert not any(bad in guard_stdout for bad in ['warning:', 'error:', 'sorryAx'])
    for name in names:
        line = next(line for line in guard_stdout.splitlines() if "'"+name+"'" in line)
        if 'does not depend on any axioms' not in line:
            axioms = line.split('depends on axioms: [', 1)[1].rstrip(']').split(', ')
            assert set(axioms) <= {'propext', 'Quot.sound', 'Classical.choice'}, axioms
    assert source.read_bytes() == original
    assert local_dependencies(original.decode()) == dependencies
    receipt = dict(source=source.name, source_git=git_hash(original), source_base=args.base,
                   lean_version=subprocess.check_output([args.lean, '--version'], text=True).strip(),
                   command=command, status=checked.returncode, stdout_stderr=stdout,
                   olean_sha256=hashlib.sha256(compiled.read_bytes()).hexdigest(),
                   local_dependencies=dependencies, guard=guard, guard_command=guard_command,
                   guard_exit=checked_guard.returncode, guard_stdout=guard_stdout,
                   guard_stderr=checked_guard.stderr.decode(),
                   maximum_child_resident_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    Path(module+'-receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print(receipt['source_git'], guard_stdout, flush=True)


if __name__ == '__main__':
    main()
