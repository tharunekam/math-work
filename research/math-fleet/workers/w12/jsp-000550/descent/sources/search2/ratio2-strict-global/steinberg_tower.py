"""The 16-dimensional Galois module and a Sylow restriction check."""
from frobenius import ACT,actions,pivots,combine
import json

def main():
    cols=actions['P45']; base={};vectors=[]
    for z in cols:
        x=z;b=0
        while x and x.bit_length() in base:
            u,t=base[x.bit_length()];x^=u;b^=t
        if x:
            q=1<<len(vectors);base[x.bit_length()]=(x,q^b);vectors.append(z)
    assert len(vectors)==16
    def coords(x):
        b=0
        while x:
            u,v=base[x.bit_length()];x^=u;b^=v
        return b
    mats=[];sy=[]
    for _,f,_ in ACT:
        rows=[coords(sum(1<<f[j] for j in range(45) if (z>>j)&1)) for z in vectors]
        mats.append(sum(v<<(16*i) for i,v in enumerate(rows)))
        if f[0]==0:sy.append(rows)
    rank=len(pivots(mats));assert rank==256 and len(sy)==16
    orbitgen=next(x for x in range(1,1<<16) if len(pivots([combine(x,m) for m in sy]))==16)
    print(json.dumps({'degree':720,'totally_complex_places':360,'projected_module_dimension':16,'matrix_algebra_dimension':rank,'sylow_size':16,'regular_orbit_generator_in_chosen_basis':orbitgen,'ordinary_tower_trigger_c_at_least':3},indent=2))
if __name__=='__main__':main()
