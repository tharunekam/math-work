"""Find exact rational polynomial identities giving a universal lower bound for canonical Kummer height."""
import argparse
import json
import itertools
from pathlib import Path
import subprocess
import tempfile
import sympy as sym

HERE=Path(__file__).resolve().parent
def mons(d):
    return [tuple(term.count(j) for j in range(4)) for term in itertools.combinations_with_replacement(range(4),d)]
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--gp',required=True);parser.add_argument('--ratio',required=True,type=int,choices=(3,43));args=parser.parse_args();a,b=((3,4) if args.ratio==43 else (1,3))
    T,N,Y,x=sym.symbols('T N Y x')
    D=9*a*a*x**6+16*a*b*x**5-50*a*b*x**3+16*a*b*x+9*b*b
    f0=18*b*b+16*a*b*T-50*a*b*T*N+16*a*b*T*N**2+18*a*a*N**3
    discr=T**2-4*N
    FK=discr*Y**2-2*f0*Y+sym.cancel((f0**2-4*sym.resultant(x*x-T*x+N,D,x))/discr)
    pols=[{(4-sum(e),)+tuple(e):int(c)for e,c in sym.Poly(FK,T,N,Y).terms()}]
    four=mons(4);four.remove((0,2,0,2))
    d=json.loads((HERE/f'r{args.ratio}/duplication.json').read_text())['coefficients']
    pols.extend({e:c for e,c in zip(four,d[i*34:(i+1)*34])if c}for i in range(4))
    nine=mons(9);key={e:i for i,e in enumerate(nine)};n=len(nine)
    cols=[]
    for f in pols:
        for z in mons(5):
            row=[0]*n
            for e,c in f.items():row[key[tuple(x+y for x,y in zip(e,z))]]=c
            cols.append(row)
    target=[key[tuple(9*int(j==k)for j in range(4))]+1 for k in range(4)]
    prog=f'cols={cols}; M=matrix({n},{len(cols)},i,j,cols[j][i]); ni=matindexrank(Mod(M,65537)); if(#ni[1]!={n},error("deficient Macaulay space"));\n'
    prog+=f'MM=matrix({n},{n},i,j,M[i,ni[2][j]]);k={target};B=matrix({n},4,i,j,i==k[j]);Z=matsolve(MM,B);if(MM*Z!=B,error("identity"));\n'
    prog+='d=denominator(Z); w=d*Z; print([d,vecmax(vector(4,j,vecsum(apply(abs,Vec(w[,j])))))]);\n'
    with tempfile.TemporaryDirectory()as td:
        f=Path(td)/'bound.gp';f.write_text(prog)
        r=subprocess.run([args.gp,'-fq','-s','350M',str(f)],capture_output=True,check=True,text=True)
    if r.stderr:raise RuntimeError(r.stderr)
    denom,total=json.loads(r.stdout);bits=total.bit_length()
    # Arch scale d and finite factor d cancel. The product-formula loss is just log(total).
    C=(7*bits+29)//30
    return dict(ratio=args.ratio,polynomial_degree=9,num_monomials=n,matrix_columns=len(cols),common_denominator=denom,
                maximum_integer_row_one_norm=total,norm_upper_power_of_two=bits,
                height_difference_lower_error_bound=C)
if __name__=='__main__':print(json.dumps(main(),indent=2))
