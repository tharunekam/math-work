from itertools import combinations_with_replacement
import subprocess


def levels(caps):
    totals = [0]*(len(caps)+1)
    def visit(row):
        totals[len(row)]+=1
        if len(row)==len(caps):
            return
        if not row:
            visit((0,))
            return
        for x in range(row[-1]+1, caps[len(row)]+1):
            extension=row+(x,)
            values=list(map(sum,combinations_with_replacement(extension,3)))
            if len(values)==len(set(values)):
                visit(extension)
    visit(())
    return totals


examples=[(2,1,8),(3,1,7),(4,15,64),(5,15,64),(6,33,125),(7,104,343)]
for depth,p,q in examples:
    for strict in (0,1):
        caps=[(p*i**3-strict)//q for i in range(1,depth+1)]
        out=subprocess.check_output(['./verify_pairs',str(depth),str(p),str(q),str(strict)],text=True)
        assert list(map(int,out.splitlines()[0].split()))==levels(caps)
print('direct triple enumeration agrees with all 12 pair-difference DFS depth profiles')
