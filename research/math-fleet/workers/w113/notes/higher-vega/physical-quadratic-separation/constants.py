"""Recompute compact-quadratic separation exponents from the physical graphs and signed charts."""
from fractions import Fraction
from math import comb
from pathlib import Path
import json
import subprocess
import sys

here = Path(__file__).resolve().parent
root = here.parent
sys.path.insert(0, str(root/'physical-degree-census'))
from physical_degree import graph

def exponent(dimension, rows, height):
    enlarged = max(height, 2*dimension + 2*rows)
    ceil_log = (enlarged-1).bit_length()
    # Round up the square-root-of-two term if dimension is odd.
    return dimension*4**dimension*(4+(dimension+1)//2+ceil_log),ceil_log

charts = json.loads(subprocess.check_output(
    ['node',root/'target-24542/three-generator-neighborhoods/price-heights.mjs','rows']))
guards = max(len(charts['base'])+len(rows) for rows in charts['cuts'])
assert guards == 60
assert max(abs(x) for rows in [charts['base'],*charts['cuts']] for row in rows for x in row) <= 140

def columns_for_graph(adj, dimension, extra_rows, physical_bound=10):
    k = len(adj)
    ind = [s for s in range(1 << k) if all(not(s & (1<<j) and s & a) for j,a in enumerate(adj))]
    maximal_count = sum(all(s & (1<<j) or s & a for j,a in enumerate(adj)) for s in ind)
    number_edges = sum(a.bit_count() for a in adj)//2
    orders = k*comb(k-1,(k-1)//2)
    # Closed chamber and simplicial bounds. Thin witnesses need only nonempty independent classes.
    rows = comb(k,k//2) + orders + len(ind) + k + extra_rows
    # Coefficients of products of affine forms with variable coefficients at most two,
    # constant term at most ten, are at most 100 for every monomial.
    height = max(2*(2*number_edges*physical_bound**2+2), 140*10*k)
    K,lg = exponent(dimension,rows,height)
    return dict(sites=k,edges=number_edges,maximal_independent_sets=maximal_count,independent_sets=len(ind),distinct_template_bound=orders,
                closed_atom_bound=rows,integer_height_bound=height,enlarged_height_log=lg,
                optimization_exponent=K,variation_exponent=K+7)

def columns(mask, dimension, extra_rows):
    rec = columns_for_graph(graph(mask),dimension,extra_rows)
    assert rec['maximal_independent_sets'] == (30 if rec['sites'] == 16 else 19)
    return rec

def ordered_vega(word, exterior):
    # The core sites are in word order. The occupied ring/apex sites follow in physical order.
    colors = ['ABC'.index(c) for c in word]
    marks = [j for j in range(8) if exterior >> j & 1]
    n = len(colors)
    def edge(i,j):
        if j < n:
            return (colors[i]+1)%3 == colors[j]
        b=marks[j-n]
        if i < n:
            return b<6 and colors[i]==b%3
        a=marks[i-n]
        if b<6:
            return b-a in (1,5)
        return (a<6 and a%2==b-6) or (a,b)==(6,7)
    adj=[0]*(n+len(marks))
    for j in range(len(adj)):
        for i in range(j):
            if edge(i,j):
                adj[i]|=1<<j
                adj[j]|=1<<i
    assert all(not (adj[i]&adj[j]) for i in range(len(adj)) for j in range(i) if adj[i]>>j&1)
    return adj
results={}
for key,mask,n,g in [('full_critical_slice',65535,14,30),('twelve_critical_slice',24542,10,19),
                     ('twelve_whole_regions',24542,11,guards)]:
    results[key]=columns(mask,n,g)
assert columns(22526,10,19) == results['twelve_critical_slice']
# Every proper rigid face of the 16-site graph has at most fifteen sites.
# Larger global 16-site bounds on its edges/independent sets suffice for all of them.
rows = comb(15,7) + 15*comb(14,7) + 443 + 15
height=2*(2*41*100+2)
K,h=exponent(14,rows,height)
results['rigid_proper_faces']=dict(closed_atom_bound=rows,integer_height_bound=height,
                                   enlarged_height_log=h,optimization_exponent=K,variation_exponent=K+7)
heights=json.loads((root/'target-24542/three-generator-neighborhoods/heights-and-radii.json').read_bytes())
H=max(x[2]for x in heights['heights'])
assert H==300 and max(heights['heights'][i][2]for i in [7,85,87])==280
height=2*(43236*H**2+4)
K,h=exponent(2,comb(12,6)+5544+131+3,height)
results['original_triangles']=dict(max_primitive_mass=H,integer_height_bound=height,
                                  enlarged_height_log=h,optimization_exponent=K,
                                  variation_exponent=K+(200*H**2-1).bit_length())
for word, exterior, owners in [('ACBACBACB',63,18),('ACBACBACBACBA',85,29),('CBACBACBACBA',87,30)]:
    adj=ordered_vega(word,exterior)
    rec=columns_for_graph(adj,len(adj)-2,owners)
    assert rec['maximal_independent_sets']==owners
    results[word+'-'+str(exterior)]=rec
assert all(Fraction(1,2**min(40,r['variation_exponent']))<Fraction(1,690) for r in results.values())
print(json.dumps(results,indent=2))
