"""Audit both explicit complexes using modular elimination and integer Hadamard bounds."""
from math import comb, prod, isqrt
from itertools import combinations, permutations
from pathlib import Path
from hashlib import sha256
import json
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

d=Path(__file__).resolve().parent.parent/'finite'
a5=d/'checkpoint-a5-411fc49967da'
poincare=d/'checkpoint-poincare-5295f0158ffd'
root='94f33fe0d27ee2528a59907c08ccc93217e8ae62'
H=lambda f:sha256(f.read_bytes()).hexdigest()
def checked_manifest(where, certname, filehash, manhash=None):
    j=json.loads((where/'manifest.json').read_bytes())
    assert j['canonical_statement_blob']==root
    assert all(H(where/k)==v for k,v in j['files'].items())
    assert H(where/certname)==filehash
    if manhash: assert H(where/'manifest.json')==manhash
    return json.loads((where/certname).read_bytes())

def facets(face): return [face[:i]+face[i+1:] for i in range(len(face))]
def signed(rows,cols):
    assert len(rows)==len(cols) and len(set(rows))==len(rows) and len(set(cols))==len(cols)
    a=np.zeros((len(rows),len(cols)),dtype=np.int64)
    idx={t:i for i,t in enumerate(rows)}
    for j,t in enumerate(cols):
        for k,r in enumerate(facets(t)):
            if r in idx: a[idx[r],j]=(-1)**k
    return a

def prime(p):
    return p>2 and p%2==1 and all(p%i for i in range(3,isqrt(p)+1,2))

def modular_det(a,p):
    a=a%p
    val=1
    for j in range(len(a)):
        rr=np.flatnonzero(a[j:,j])
        if not len(rr): return 0
        i=j+int(rr[0])
        if i!=j:
            a[[i,j],:]=a[[j,i],:]
            val=-val
        piv=int(a[j,j])
        val=val*piv%p
        rows=np.flatnonzero(a[j+1:,j])+j+1
        if len(rows):
            factors=(a[rows,j]*pow(piv,-1,p))%p
            a[rows,j:]=(a[rows,j:]-factors[:,None]*a[j,j:])%p
    return val

def certify(rows,cols,expected=None):
    a=signed(rows,cols)
    bound=isqrt(prod(map(int,(a*a).sum(axis=0))))
    assert bound>0
    n=1000000007;primeproduct=1;observed=[]
    while primeproduct<=bound+1:
        while not prime(n): n+=2
        det_mod=modular_det(a,n)
        if expected is None:
            assert det_mod==1 or det_mod==n-1
            expected=1 if det_mod==1 else -1
        assert det_mod==expected%n
        observed.append([n,det_mod]);primeproduct*=n;n+=2
    assert len({p for p,_ in observed})==len(observed) and primeproduct>bound+1
    return {'size':len(cols),'signed_integer_determinant':expected,'integer_hadamard_bound':str(bound),
            'prime_product':str(primeproduct),'prime_and_residue':observed}

def replay_pairs(all_tetra, all_tri, triangles,tops,steps):
    for t_idx,r_idx in steps:
        top=all_tetra[t_idx];ridge=all_tri[r_idx]
        assert top not in tops and set(facets(top))-triangles=={ridge}
        triangles.add(ridge);tops.add(top)
    assert all(set(facets(t))<=triangles for t in tops)

def final_check(V,triangles,tops,basis,expected_missing):
    all_tetra=list(combinations(V,4)); all_tri=list(combinations(V,3))
    missing=[t for t in all_tri if t not in triangles]
    assert set(missing)==set(expected_missing) and len(missing)==len(basis)
    selected=[all_tetra[i] for i in basis]
    assert set(selected).isdisjoint(tops) and len(selected)==len(set(selected))
    relative=certify(missing,selected,-1)
    finished=sorted(tops|set(selected))
    chart=[t for t in all_tri if V[0] not in t]
    assert len(finished)==comb(len(V)-1,3)
    absolute=certify(chart,finished)
    return {'input_f_vector':[len(V),comb(len(V),2),len(triangles),len(tops)],
            'Y_f_vector':[len(V),comb(len(V),2),len(all_tri),len(finished)],
            'relative_completion':relative,'absolute_completed_cycle_chart':absolute,
            'source_contained':set(tops)<=set(finished) and set(triangles)<=set(all_tri),
            'missing_triangles_added':len(missing),'new_tetrahedra':len(selected),
            'single_elementary_top_expansions_available_before_completion':sum(len(set(facets(t))-triangles)==1 for t in all_tetra)}
def audit_a5():
    r=checked_manifest(a5,'example-364726-7.json','411fc49967da9c67e1528f4d1b9dc82698e5a368e9a62838fce41d812a2fe2fa')
    V=tuple(range(r['m'])); assert len(V)==13
    t3=list(combinations(V,3)); t4=list(combinations(V,4))
    initial=[t3[i] for i in r['initial_integral_two_tree']]
    initial_minor=certify(list(combinations(V[1:],2)),initial,1)
    tops=set(); tri=set(initial)
    replay_pairs(t4,t3,tri,tops,r['elementary_expansions'])
    assert len(tops)==len(r['elementary_expansions'])==40
    pp=[p for p in permutations(range(5)) if sum(p[i]>p[j] for i,j in combinations(range(5),2))%2==0]
    gains=[[pp[k] for k in row] for row in r['edge_gains']]
    mult=lambda p,q:tuple(p[i] for i in q)
    identity=tuple(range(5))
    assert all(gains[i][i]==identity and all(mult(gains[i][j],gains[j][i])==identity for j in V) for i in V)
    assert all(mult(gains[i][j],gains[j][k])==gains[i][k] for i,j,k in tri)
    elements=[Permutation(list(mult(mult(gains[0][i],gains[i][j]),gains[j][0]))) for i,j in combinations(V[1:],2)]
    order=int(PermutationGroup(elements).order())
    assert order==60
    result=final_check(V,tri,tops,r['matroid_intersection']['basis'],[t3[i] for i in r['missing']])
    assert result['single_elementary_top_expansions_available_before_completion']==0
    return {**result,'initial_2_tree':initial_minor,'replayed_free_triangle_tetrahedron_pairs':len(tops),
            'fundamental_group_quotient_order':order,'quotient_check':'Even permutations as edge gains, triangle relations on every input face, and independent Schreier–Sims group order on based chord holonomies.'}

def audit_poincare():
    r=checked_manifest(poincare,'poincare-364725.json','5295f0158ffd1d33d2e9bb7c69ae0951adca65e6c8134846c6cd4e49390b6cda','5529b35a4b563b1f708fa292f8e9785ee98802a5e96604f4532132d7533d90df')
    source=poincare/'poincare-16-sage.json'
    assert H(source)==r['source_file_sha256']=='7750fee037ffdf36ebb07b7c7387c39ed1b43fe6ecbd8a5ed6fdda06106ec7ae'
    p=json.loads(source.read_bytes());V=tuple(p['vertices']);assert V==tuple(r['vertices'])==tuple(range(1,17))
    assert r['source_git_blob']==p['source_git_blob']=='81cab1f074f7856034197509769b0fbbc3c94443'
    original={tuple(t) for t in p['facets']};assert len(original)==90
    tops=set(map(tuple,r['present_original_tetrahedra']))
    hole=tuple(r['puncture']);assert hole==(1,2,4,9) and tops==original-{hole}
    tri={s for t in original for s in facets(t)}; E={e for s in tri for e in facets(s)}
    dual=list(map(tuple,r['original_dual_graph_tree_rows']))
    tree=set(map(tuple,r['original_graph_tree']))
    assert len(E)==106 and len(tri)==180 and all(sum(s in facets(t) for t in original)==2 for s in tri)
    assert tree<=E and len(tree)==15
    visited={V[0]}
    for _ in V: visited|={v for e in tree if visited.intersection(e) for v in e}
    assert visited==set(V)
    dual_minor=certify(dual,sorted(tops),1)
    chord_minor=certify(sorted(E-tree),sorted(tri-set(dual)),-1)
    for a,t in r['edge_and_triangle_pairs']:
        a,t=tuple(a),tuple(t)
        assert a not in E and t not in tri and set(facets(t))-E=={a}
        E.add(a);tri.add(t)
    assert E==set(combinations(V,2))
    t3=list(combinations(V,3));t4=list(combinations(V,4))
    steps=r['triangle_tetrahedron_steps_as_tet_then_triangle_indices']
    replay_pairs(t4,t3,tri,tops,steps)
    result=final_check(V,tri,tops,r['matroid_intersection']['basis'],[t3[i] for i in r['missing_triangle_indices']])
    assert result['input_f_vector']==r['input_face_counts']
    return {**result,'puncture':hole,'original_dual_minor':dual_minor,'original_chord_minor':chord_minor,
            'initial_punctured_face_counts':[16,106,180,89],'replayed_free_edge_triangle_pairs':len(r['edge_and_triangle_pairs']),
            'replayed_free_triangle_tetrahedron_pairs':len(steps),'published_data_sha256':H(source)}
if __name__=='__main__':
    print(json.dumps({'determinant_method':'Independent exact reduction modulo distinct proven primes, with integer Hadamard bound from column norms. The product exceeds the bound plus one, so residues of the same sign ±1 determine that determinant as an integer. No source verifier or matroid-intersection search was invoked.',
                      'm13':audit_a5(),'m16':audit_poincare()},indent=2))
