"""Build the rank/leaf/archive union by external sorting and scan every wedge."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument('cp33',type=Path)
parser.add_argument('--bound',type=int,default=3)
parser.add_argument('--exact-all',action='store_true')
parser.add_argument('--three-edge',action='store_true')
parser.add_argument('--tmpdir',type=Path,default=None)
args = parser.parse_args()
sys.path.insert(0,str(args.cp33.resolve()))
import search
from positive_sum_grid import expand, POINTS


def run(cmd, output=None):
    subprocess.run(cmd,check=True,env={**os.environ,'LC_ALL':'C'},stdout=output)


class StreamGraph(search.Graph):
    """The full scan needs only edge existence. Deduplicate exact pairs on disk."""
    def __init__(self):
        self.neighbors = ()

    def edge(self,pivot,a,b,source):
        x,y = search.rat(a,pivot),search.rat(b,pivot)
        u,v = sorted((f'{x[0]}/{x[1]}',f'{y[0]}/{y[1]}'))
        edges.write(f'{u} {v}\n')


with tempfile.TemporaryDirectory(dir=args.tmpdir) as scratch:
    folder=Path(scratch)
    search.Graph=StreamGraph
    with (folder/'raw').open('w') as edges:
        graph,families = expand(args.bound)
    opts=['sort','-S','28M','-T',str(folder)]
    with (folder/'edges').open('w') as f:
        run(opts+['-u',str(folder/'raw')],f)
    (folder/'raw').unlink()
    with (folder/'ends').open('w') as f:
        run(['awk','{print $1; print $2}',str(folder/'edges')],f)
    with (folder/'vertices').open('w') as f:
        run(opts+['-u',str(folder/'ends')],f)
    (folder/'ends').unlink()
    with (folder/'map').open('w') as f:
        run(['awk','{print $1,NR-1}',str(folder/'vertices')],f)
    with (folder/'partial').open('w') as f:
        run(['join','-o','2.2,1.2',str(folder/'map'),str(folder/'edges')],f)
    with (folder/'sorted').open('w') as f:
        run(opts+['-k1,1',str(folder/'partial')],f)
    (folder/'partial').unlink()
    with (folder/'ids').open('w') as f:
        run(['join','-o','2.2,1.2',str(folder/'map'),str(folder/'sorted')],f)
    nv=int(subprocess.check_output(['wc','-l'],stdin=(folder/'vertices').open('rb')))
    ne=int(subprocess.check_output(['wc','-l'],stdin=(folder/'edges').open('rb')))
    ids_count=int(subprocess.check_output(['wc','-l'],stdin=(folder/'ids').open('rb')))
    assert ids_count==ne
    with (folder/'graph').open('w') as f:
        print(nv,ne,file=f,flush=True)
        run(['awk','-F/','{print $1,$2}',str(folder/'vertices')],f)
        run(['cat',str(folder/'ids')],f)
    for name in ('map','vertices','ids','edges','sorted'):
        (folder/name).unlink()
    run(['c++','-O3','-std=c++17',str(Path(__file__).with_name('cube_sieve.cpp')),
         '-lgmpxx','-lgmp','-o',str(folder/'scan')])
    cmd=[str(folder/'scan'),str(folder/'graph')]
    if args.exact_all:
        cmd.append('--exact-all')
    if args.three_edge:
        cmd.append('--three-edge')
    scan=json.loads(subprocess.check_output(cmd))
print(json.dumps({'bound':args.bound,
                  'points_sha256':hashlib.sha256(POINTS.read_bytes()).hexdigest(),
                  'edges':ne,'vertices':nv,'scan':scan,'positive_sum_families':families},indent=2))
