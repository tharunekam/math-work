"""Four finite joint shapes of the unlimited special-class theorem."""
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
spec=spec_from_file_location('sheets',Path(__file__).with_name('verify-five-nonaxial-classes.py'))
sheets=module_from_spec(spec)
spec.loader.exec_module(sheets)
n=101
for num,den in ((2,1),(3,1),(1,2),(3,2)):
    x=num*pow(den,-1,n)%n
    W1={0,1,-1,2,-2}
    W2={0,x,-x}|({1,-1} if (num,den)==(2,1) else set())
    universe={a%n for a in range(-3,4)}|{(w+j*x)%n for w in W2 for j in (-1,0,1)}
    magnitudes=sorted({min(a,(-a)%n) for a in universe})
    worst=999
    for mask in range(1<<len(magnitudes)):
        A={v%n for i,a in enumerate(magnitudes) if mask&(1<<i) for v in (a,-a)}
        main=sheets.deficit(W1,n,axis_mask=A)
        second=sheets.deficit(W2,n,step=x,axis_mask=A)
        slack=2*(len(A)+4-int(0 in A))-main-second
        assert slack>=0,(num,den,A,slack)
        worst=min(worst,slack)
    assert len(universe)==9 and worst==0
    print(f'x={num}/{den}, {1<<len(magnitudes)} masks, minimum doubling slack {worst}.')
