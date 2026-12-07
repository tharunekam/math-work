"""Compare independent reverse-section and forward right-front sweeps at identical precisions."""
import hashlib,json,sys
from pathlib import Path
root=Path(sys.argv[1]);minimum=int(sys.argv[2]);maximum=int(sys.argv[3])
def read(name):
    rows={}
    for line in (root/name).read_text().splitlines():
        r,width,count,*values=map(int,line.split())
        assert len(values)==len(set(values))==count
        rows[r]={'bits':width,'admissible_half_size_residues':sorted(values)}
    return rows
a=read('singleton-diagonal-r34.txt');b=read('rightfront-r34.txt')
assert all(r in a and r in b and a[r]==b[r] for r in range(minimum,maximum+1))
files=['singleton-diagonal.cpp','rightfront-independent.cpp','singleton-diagonal-r34.txt','rightfront-r34.txt']
print(json.dumps({'kind':'independent-exhaustive-integer-computation','maximum_rank':maximum,'ranks_compared':list(range(minimum,maximum+1)),'period':2**maximum,'result':a[maximum],'upper_natural_density_bound_for_positive_circumferences':{'numerator':len(a[maximum]['admissible_half_size_residues']),'denominator':2**(maximum+1)},'commands':['g++ -O3 -std=c++17 singleton-diagonal.cpp -o reverse','./reverse 34 > singleton-diagonal-r34.txt','g++ -O3 -std=c++17 rightfront-independent.cpp -o forward','./forward 34 > rightfront-r34.txt','python compare-diagonals.py . 21 34'],'sources_and_results':{f:hashlib.sha256((root/f).read_bytes()).hexdigest() for f in files},'numerical_lean_receipt':None,'registered_frequency_root':'OPEN'},indent=2))
