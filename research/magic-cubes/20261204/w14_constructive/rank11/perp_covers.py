"""Search separate primitive diagonal covers of a positive rank-eleven rectangle."""
from incident_factors import *
import contextlib,io
sys.path.insert(0,str(here.parent.parent/'global2'))
from third_gap_lattice_data import covers,lattices
def run(wanted):
    with contextlib.redirect_stdout(io.StringIO()):cc=read(12)
    jobs=[]
    for i,j in wanted:
        h,d,data=cc[i,j];fs=dict(data)
        for abc in covers(fs):
            L=lattices(abc,fs)
            if L:jobs.append([i*100+j,d,list(abc),L]);print(i,j,'cover',abc,'lattices',prod(len(a[3]) for a in L),flush=True)
    path=here/'perp_rational_jobs.gp';path.write_text('jobs='+str(jobs)+';\n')
    src=(here.parent.parent/'global2/third_gap_lattice.gp').read_text().splitlines()
    (here/'perp_rational.gp').write_text('read("'+path.name+'");\n'+'\n'.join(src[1:])+'\n')
if __name__=='__main__':run([(0,1),(0,5)])
