"""Build or replay the compact Q5 LRAT and prepare its relative Lean input.

Use `pack` with CaDiCaL 2.1.3 to regenerate the archive. Use `check` to
independently replay the packaged proof. `stage DIR` also creates the three
inputs needed for a standalone Lean check in DIR. No solver is needed for
checking or staging an existing archive.
"""
import argparse
from hashlib import sha256
from io import BytesIO
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from cube_sat_replay import cube_encoding, dimacs, replay

HERE = Path(__file__).resolve().parent
CERT = 'q5_empty56.lrat.xz'
PLAIN = 'q5_empty56.lrat'
CLAUSES = 3460
RAW_LIMIT = 5_000_000
COMPRESSED_LIMIT = 2_000_000
FULL_LRAT = '71e61d3cc7c88a2a0e2b093f261b4b0a9a6f4dee567c0b6d49204a786510a92c'
FIXED_CNF = '56c4b5796832fb723774883845ebc8517a2c1d096afaa724c128724d540c608d'


def check(value, message):
    if not value:
        raise ValueError(message)


def compress_proof(solver, content):
    version = subprocess.check_output([solver, '--version'], text=True).strip()
    check(version == '2.1.3', 'generating this exact receipt requires CaDiCaL 2.1.3')
    kept = {}
    digest = sha256()
    last = None
    with TemporaryDirectory() as temp:
        cnf = Path(temp) / 'q5.cnf'
        cnf.write_bytes(content)
        args = [solver, '--lrat', '--no-binary', '-q', '-t', '60', str(cnf), '-']
        with subprocess.Popen(args, stdout=subprocess.PIPE) as proc:
            for row in proc.stdout:
                if not row[:1].isdigit():
                    continue
                digest.update(row)
                prefix = row.split(maxsplit=2)
                if prefix[1] != b'd':
                    last = int(prefix[0]); kept[last] = row
        check(proc.returncode == 20 and digest.hexdigest() == FULL_LRAT,
              'solver did not produce the independently replayed full LRAT trace')
    # Traverse hints backwards from the learned empty clause, keeping each
    # initial clause and all ancestors of each retained RUP justification.
    todo, needed = [last], set()
    while todo:
        ident = todo.pop()
        if ident <= CLAUSES or ident in needed:
            continue
        needed.add(ident)
        fields = kept[ident].split()
        split = fields.index(b'0')
        todo.extend(map(int, fields[split+1:-1]))
    # Dense renumbering makes each learned clause the next formula index.
    # Initial DIMACS clause IDs stay fixed and each RUP hint is remapped.
    ordered = sorted(needed)
    rename = {old: CLAUSES+i for i, old in enumerate(ordered, 1)}
    compact = BytesIO()
    for ident in ordered:
        fields = kept[ident].split()
        split = fields.index(b'0')
        hints = [str(rename.get(x,x)).encode() for x in map(int, fields[split+1:-1])]
        compact.write(b' '.join([str(rename[ident]).encode(), *fields[1:split+1], *hints, b'0\n']))
    return lzma.compress(compact.getvalue(), format=lzma.FORMAT_XZ, preset=6)


def verify(payload, clauses):
    check(len(payload) <= COMPRESSED_LIMIT, 'oversize compressed certificate')
    decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=64 << 20)
    plain = decoder.decompress(payload, max_length=RAW_LIMIT + 1)
    check(decoder.eof and not decoder.unused_data and len(plain) <= RAW_LIMIT,
          'incomplete, concatenated, or oversize LRAT certificate')
    receipt = replay(clauses, BytesIO(plain))
    check(receipt['final_empty'] and receipt['rup_additions'] == 28399 and receipt['deletion_actions'] == 0,
          'invalid trimmed RUP proof')
    receipt.update(compressed_bytes=len(payload), compressed_sha256=sha256(payload).hexdigest(),
                   cnf_sha256=FIXED_CNF, clauses=CLAUSES, full_lrat_sha256=FULL_LRAT)
    return plain, receipt


def write_lean_trace(path, plain):
    """Emit standard-library action literals with a bounded size per declaration."""
    block_names = []
    pending = []
    with path.open('w', encoding='utf-8', newline='\n') as output:
        output.write('import Std.Tactic.BVDecide.LRAT.Actions\n\n'
                     'namespace MathFleet.W58.CubeSat\nopen Std.Tactic.BVDecide\n'
                     'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n')

        def flush():
            name = f'q5Block{len(block_names)}'
            block_names.append(name)
            output.write(f'private def {name} : Array LRAT.IntAction := #[\n  ')
            output.write(',\n  '.join(pending))
            output.write(']\n\n')
            pending.clear()

        for line in BytesIO(plain):
            words = line.decode('ascii').split()
            cut = words.index('0')
            literals, hints = words[1:cut], words[cut+1:-1]
            hint_array = '#[' + ','.join(hints) + ']'
            if literals:
                literal_array = '#[' + ','.join(literals) + ']'
                action = f'.addRup {words[0]} {literal_array} {hint_array}'
            else:
                action = f'.addEmpty {words[0]} {hint_array}'
            pending.append(action)
            if len(pending) == 32:
                flush()
        if pending:
            flush()
        output.write('def proofQ5 : Array LRAT.IntAction := #[' +
                     ','.join(block_names) + '].flatten\n\nend MathFleet.W58.CubeSat\n')


def stage_into(directory, plain):
    directory.mkdir(parents=True, exist_ok=True)
    (directory / PLAIN).write_bytes(plain)
    write_lean_trace(directory / 'CubeSatQ5Trace.lean', plain)
    for name in ['CubeSatQ4.lean', 'CubeSatQ5.lean']:
        shutil.copyfile(HERE / name, directory / name)


def lean_inside_lake(directory):
    # Capture the exact toolchain selected by `lake env` before changing cwd.
    prefix = subprocess.check_output(['lean', '--print-prefix'], text=True).strip()
    lean = str((Path(prefix) / 'bin' / 'lean').resolve())
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    print(version, flush=True)
    check('version 4.33.1' in version, 'expected the pinned Lean 4.33.1 toolchain')
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env.get('LEAN_PATH', '').split(os.pathsep)]
    env['LEAN_PATH'] = os.pathsep.join([str(directory.resolve()), *paths])
    for name in ['CubeSatQ4', 'CubeSatQ5Trace', 'CubeSatQ5']:
        command = [lean, '-DwarningAsError=true', '-o', name+'.olean', name+'.lean']
        print(f'cwd={directory} command={command!r}', flush=True)
        subprocess.run(command, cwd=directory, env=env, check=True)
        print(f'{name} exit 0', flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cmd = cli.add_subparsers(dest='mode', required=True)
    make = cmd.add_parser('pack'); make.add_argument('--cadical', default='cadical')
    cmd.add_parser('check')
    stage = cmd.add_parser('stage'); stage.add_argument('directory', type=Path)
    lean = cmd.add_parser('lean'); lean.add_argument('formal_project', type=Path)
    inside = cmd.add_parser('_lake'); inside.add_argument('directory', type=Path)
    args = cli.parse_args()
    if args.mode == '_lake':
        lean_inside_lake(args.directory)
        return
    variables, clauses = cube_encoding(5,56)
    content = dimacs(variables, clauses)
    check(len(clauses) == CLAUSES and sha256(content).hexdigest() == FIXED_CNF, 'wrong input CNF')
    payload = compress_proof(args.cadical, content) if args.mode == 'pack' else (HERE/CERT).read_bytes()
    plain, receipt = verify(payload, clauses)
    if args.mode == 'pack':
        (HERE/CERT).write_bytes(payload)
    elif args.mode == 'stage':
        stage_into(args.directory, plain)
    elif args.mode == 'lean':
        with TemporaryDirectory() as temp:
            stage_into(Path(temp), plain)
            subprocess.run(['lake', 'env', sys.executable, str(Path(__file__).resolve()),
                            '_lake', temp], cwd=args.formal_project, check=True)
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
