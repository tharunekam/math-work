"""Check the literal input polynomials and the explicit projection-height bound for two Vega16 supports."""
from pathlib import Path
from hashlib import sha256
import json
import numpy as np
from verify_strict_joins import adjacent,HOST_EDGES
D=Path(__file__).resolve().parent
PINS={'deletion_commit':'49ef5bba309c8787d8b4f46188bda5060ab80502','thick_core_commit':'ab193554dc168e53c14ac59281f02310ee8cff73'}

def initial(mask):
    sites=[i for i in range(16)if mask>>i&1];n=len(sites);assert n==12
    A=np.array([[int(adjacent(i,j))for j in sites]for i in sites],np.int32)
    assert np.array_equal(A,A.T)and not A.diagonal().any()and not np.diag(A@A@A).any()
    bits=(np.arange(4096)[:,None]>>np.arange(n))&1
    ms=[0]*n;win=[None]*n;count=0
    for p in range(n):
        masks=np.flatnonzero(bits[:,p]==0);g=bits[masks].astype(np.int32)
        linear=50*g*A[p]
        Q=100*g[:,:,None]*g[:,None,:]*(A[None,:,:]-A[p,None,:]-A[p,:,None])
        d=np.arange(n);Q[:,d,d]//=2
        for k in range(n):
            r=[j for j in range(n)if j!=k];b=linear[:,k];c=Q[:,k,k];ck=Q[:,:,k]
            h=np.abs(-2+b+c)
            for i in r:
                h+=np.abs(linear[:,i]-b-2*c+ck[:,i]);h+=np.abs(Q[:,i,i]+c-ck[:,i])
            for z,i in enumerate(r):
                for j in r[z+1:]:h+=np.abs(Q[:,i,j]+2*c-ck[:,i]-ck[:,j])
            best=int(h.max())
            if best>ms[k]:ms[k]=best;win[k]=[p,int(masks[h.argmax()])]
            count+=len(g)
    # Every linear eligibility and every class-floor atom has initial one-norm <=80
    # and substitution of the dependent variable costs at most twelve.
    assert max(ms)<2**22 and 80*12<2**22
    return {'physical_mask':mask,'sites':sites,'undirected_edges':int(A.sum()//2),'quadratic_template_eliminations':count,
            'initial_maximum_norm_per_eliminated_site':ms,'attaining_local_pivot_and_full_mask':win}

def main():
    raw=(D/'Rigid-eleven-site-maps.json').read_bytes();assert sha256(raw).hexdigest()=='e51f7422a30a96a129f4a4cb015f29f0b189510cdc4abe11794cb33baca1920c'
    maps=json.loads(raw);assert maps['vega13_equality_blob']=='64e92b6e300ca963f58f6c3ecfdf475ed98369f5'
    assert maps['vega13_adjacency']==[sum(1<<k for k in range(13)if tuple(sorted((j,k)))in HOST_EDGES)for j in range(13)]
    targets={};edgechecks=0
    for mask in (22526,24542):
        rows=maps['targets'][str(mask)];sites=[i for i in range(16)if mask>>i&1];assert sorted(r['deleted']for r in rows)==sites
        for r in rows:
            actual=[j for j in sites if j!=r['deleted']];assert actual==r['sites'] and sum(1<<j for j in actual)==r['support']
            col=r['image'];name=r['target'];assert len(col)==11 and name in ('Vega13','A4')
            assert all(0<=x<(13 if name=='Vega13'else 11)for x in col);targets[name]=targets.get(name,0)+1
            for i,u in enumerate(actual):
                for j,v in enumerate(actual[:i]):
                    if adjacent(u,v):
                        assert tuple(sorted((col[i],col[j])))in HOST_EDGES if name=='Vega13' else (col[i]-col[j])%11 in (4,5,6,7)
                        edgechecks+=1
    data=[initial(x)for x in [22526,24542]]
    h_init=max([80*12]+[v for r in data for v in r['initial_maximum_norm_per_eliminated_site']]).bit_length()
    # D_k <= 2^d; h_k=log2 H_k <= h0 * prod(4D_l).
    d=1;sumd=0
    for j in range(10):sumd+=d;d=1+2*d
    assert d==2047 and sumd==2036
    hbits=20+sumd+(h_init-1).bit_length()
    assert hbits<=2061
    return {**PINS,'deletion_map_sha256':sha256(raw).hexdigest(),'deletion_maps_by_target':targets,'original_deletion_edge_images_checked':edgechecks,'original_graph_tables':data,'initial_degree':2,'initial_coefficient_norm_bound_exponent':h_init,
            'initial_distinct_atom_count_upper':3*12*2**11+2**12+24,'number_of_eliminated_variables':10,
            'final_degree_exponent':d,'sum_prior_degree_exponents':sumd,'final_log2_height_upper_power_of_two':hbits,
            'chosen_coordinate_collar':'2^(-2^2062)','endpoint_count_total':sum(r['quadratic_template_eliminations']for r in data)}
if __name__=='__main__':print(json.dumps(main(),indent=2))
