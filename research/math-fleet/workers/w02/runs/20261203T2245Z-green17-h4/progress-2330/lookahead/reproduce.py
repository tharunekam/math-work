from pathlib import Path
import subprocess,sys
root=Path(__file__).resolve().parent
# argv[1] is the frozen certificate/h4.cnf from the base encoding checkpoint.
original=Path(sys.argv[1]).resolve()
import hashlib
assert hashlib.sha256(original.read_bytes()).hexdigest()=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
rows=original.read_text().splitlines()[1:21461]
rows=[l for l in rows if all(20<=abs(int(x))-1<=275 for x in l.split()[:-1])]
derived=root/'hitting/eight-proof/ap-only/interval-20-275.cnf'
derived.write_text(f'p cnf 278 {len(rows)}\n'+'\n'.join(rows)+'\n')
check=root/'hitting/verify_hitting_tree.py'
ass=root/'hitting/comparison/eight/assumptions.txt'
for path,formula in [('hitting/eight-proof',original),('hitting/eight-proof/ap-only/translated',derived)]:
    subprocess.run([sys.executable,str(check),str(root/path),str(formula),str(ass)],check=True)
