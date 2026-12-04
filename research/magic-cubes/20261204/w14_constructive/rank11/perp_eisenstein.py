"""Set up the conjugate cubic-isogeny covers of the rank-five-upper and rank-three-upper transverse curves."""
from perp_covers import *
from third_gap_descent import decompose,conjugate,eisenstein_descent
from third_gap_complex_data import mul,linear_mod
def prepare(targets):
    with contextlib.redirect_stdout(io.StringIO()):tab=read(12)
    jobs=[]
    for i,j in targets:
        _,d,fs0=tab[i,j];fs=dict(fs0);split=[p for p in fs if p%3==1]
        _,_,vs=eisenstein_descent(fs)
        for v in vs:
            if next((e for e in v if e),0)!=1:continue
            u=(1,0);M=1
            for k in range(v[0]):u=mul(u,(0,1))
            for p,e in zip(split,v[1:]):
                if e:
                    pi=decompose(p);u=mul(u,conjugate(pi) if e==1 else pi);M*=p
            a,b=u;K=3*d//M;L=[]
            for p in dict.fromkeys([*fs,3]):
                r=linear_mod(a,b,K,M,p)
                if r is None:continue
                if not r:break
                L.append([p,r])
            else:
                jobs.append([100*i+j,d,list(v),M,a,b,K,L]);print('core',i,j,'coset',v,'lattices',prod(len(t) for p,t in L),flush=True)
    (here/'perp_eisenstein_jobs.gp').write_text('jobs='+str(jobs)+';\n')
    lines=(here.parent.parent/'global2/third_gap_complex_lattice.gp').read_text().splitlines()
    (here/'perp_eisenstein.gp').write_text('read("perp_eisenstein_jobs.gp");\n'+'\n'.join(lines[1:])+'\n')
if __name__=='__main__':prepare([(0,1),(0,5)])
