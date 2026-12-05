"""Rebuild and rerun all finite checks on the explicit sample-185 assignment."""
import argparse, ctypes, hashlib, json, os, platform, shutil, subprocess, sys, tempfile
from pathlib import Path

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('hosts', nargs='?',type=Path,default=root/'guarded-185-five.json')
args=parser.parse_args()
hosts=args.hosts.resolve()
base=root/json.loads(hosts.read_text())['base']
definition=json.loads(base.read_text())
q=definition['catalogue']
assert q['factorization']==388 and q['infinity']==9 and q['type']=='6.18'
lines=(root/'k10-factorizations.txt').read_text().splitlines()
expected=[]
for fs in lines[388].split():
    matching=[(int(fs[i]),int(fs[i+1])) for i in range(0,len(fs),2)]
    winner,=[x if x!=9 else y for x,y in matching if 9 in (x,y)]
    expected.extend([x,y,winner] for x,y in matching if 9 not in (x,y))
assert expected==q['specification']
K=q['rows'];phase=q['phases']
assert K==definition['sidon_rows']
assert [[K[a]+[phase[a]],K[b]+[phase[b]],K[c]+[(phase[c]+1)%3]]
    for a,b,c in expected]==definition['long_orbit_seeds']
files=[hosts,base,root/'check-partial-hulls.cpp',root/'check-plane-classes.cpp',
    root/'vector-host-availability.hpp',root/'verify-filtered-bose.py',Path(__file__).resolve()]
hashes={f.name:hashlib.sha256(f.read_bytes()).hexdigest()for f in files}
with tempfile.TemporaryDirectory(prefix='sample-185-') as tmp:
    tmp=Path(tmp);so=tmp/'checks.so';pairs=tmp/'defects.txt'
    compiler=shutil.which('g++')
    subprocess.run([compiler,'-O2','-std=c++17','-shared','-fPIC',
        str(root/'check-plane-classes.cpp'),'-o',str(so)],check=True)
    direct=subprocess.run([sys.executable,str(root/'verify-filtered-bose.py'),str(hosts),str(pairs)],
        env={**os.environ,'BOSE_HULL_LIBRARY':str(so)},check=True,capture_output=True,text=True)
    arrays=json.loads(direct.stdout)
    C=ctypes
    D=(C.c_short*2187)(*([-1]*2187))
    for row in pairs.read_text().splitlines():
        d,t=map(int,row.split())
        D[d]=t
    w=(C.c_int*7)();stats=(C.c_longlong*3)();n=C.c_int()
    lib=C.CDLL(str(so))
    assert lib.check_host_forcing(D,w,C.byref(n))==0
    n=C.c_int()
    assert lib.possible_vector_hosts(D,w,stats,C.byref(n))==0
    receipt={
        'base':base.name,'hosts':hosts.name,'sha256':hashes,
        'compiler':subprocess.check_output([compiler,'-dumpfullversion'],text=True).strip(),
        'python':platform.python_version(),'replay':f'python verify-sample-185.py {hosts.name}',
        'independent_join_reconstruction':arrays,
        'class_screen':{'class_nodes':stats[0],'translated_class_merges_tested':stats[1],
            'initial_two_known_edge_root_classes':stats[2],'additional_native_directions_inferred':n.value,
            'minimum_remaining_host_3spaces_for_one_long_support':w[2],
            'worst_support_index_in_checker':w[3],'rank_one_restrictions':w[4],
            'rank_two_restrictions':w[5]},
        'boundary':{'all_submitted_local_27_point_tables':True,
            'all_ambient_triangle_classes_checked_for_known_join_overgrowth':True,
            'known_triple_and_four_point_component_closure_reached_fixed_point':True,
            'all_121_vector_3spaces_through_each_assigned_long_support_checked':True,
            'current_partial_assignments_extend_to_actual_balanced_geometry':'unknown',
            'host_placements_searched':'sampled randomized greedy candidates',
            'ambient_geometry_constructed':False,'upstream_theorem_proved':False}}
    print(json.dumps(receipt,indent=2))
