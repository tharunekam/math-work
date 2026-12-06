"""Rebuild the E=332, A=92 obstruction and verify each rejected triangle signature."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile
from exact_signatures import check_trace

HERE = Path(__file__).resolve().parent
EXPECTED = {4:(66,8,0,0,0), 5:(445,124,6,0,0), 6:(4277,2097,312,1,1),
            7:(53286,38142,1269,26,0), 8:(844165,735602,23128,0,0)}
EIGHT_DIGEST = 'f9226748452a239d4e9e520c91d2422ec579d18468c3df9961ae70d55aa9b199'


def compile_source(src, dst):
    subprocess.run(['g++','-pipe','-O3','-std=c++20','-Wall','-Wextra','-pedantic',
                    str(src),'-o',str(dst)],check=True)


def run(eight_roster):
    with tempfile.TemporaryDirectory() as name:
        work = Path(name)
        compile_source(HERE/'hole_shapes.cpp', work/'generate')
        compile_source(HERE/'screen.cpp', work/'screen')
        prev = work/'0.txt'
        prev.write_text(' '.join(['0']*16)+'\n')
        for h in range(1,9):
            if h == 8 and eight_roster is not None:
                shape = eight_roster
            else:
                shape = work/f'{h}.txt'
                with prev.open('rb') as inp, shape.open('wb') as out:
                    subprocess.run([str(work/'generate'),str(h)],stdin=inp,stdout=out,check=True)
            prev = shape
            if h < 4: continue
            digest = hashlib.sha256(shape.read_bytes()).hexdigest()
            if h == 8: assert digest == EIGHT_DIGEST
            with shape.open('rb') as f:
                check = subprocess.run([str(work/'screen'),str(h)],stdin=f,capture_output=True,
                                       text=True,check=True)
            line = check.stderr.splitlines()[-1]
            counts = tuple(map(int,re.findall(r'\d+',line)))
            assert counts == EXPECTED[h], (h,counts)
            signatures = check_trace(h,check.stdout)
            print(f'h={h} stages={counts} independently checked exclusions={signatures} roster={digest}',
                  flush=True)
    print('E=332, A=92 excluded on sixteen colours.',flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--eight-roster',type=Path,help='use the previously certified eight-hole roster by SHA-256')
    run(parser.parse_args().eight_roster)
