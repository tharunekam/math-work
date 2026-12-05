"""Try to falsify the finite group and independent lift claims on concrete group actions."""
from itertools import combinations, permutations, product
from math import factorial
from sympy.combinatorics import galois


def acts(p, mask):
    return sum(1 << p[i] for i in range(len(p)) if mask >> i & 1)


def odd(p):
    return sum(p[i] > p[j] for j in range(len(p)) for i in range(j)) % 2


def transitive_group_checks():
    total = primitive = jordan = proper = triples = 0
    for n in range(2,7):
        for label in getattr(galois, f'S{n}TransitiveSubgroups'):
            group = [tuple(p(i) for i in range(n)) for p in label.get_perm_group().generate_schreier_sims()]
            total += 1
            full = (1<<n)-1
            proper_blocks = [mask for mask in range(1,full) if mask.bit_count()>1
                             and all((image:=acts(p,mask))==mask or image&mask==0 for p in group)]
            if proper_blocks:
                continue
            primitive += 1
            for mask in range(1,full):
                bits = [i for i in range(n) if mask>>i&1]
                if len(bits)<2:
                    continue
                outside=[i for i in range(n) if not mask>>i&1]
                local=[p for p in group if all(p[i]==i for i in outside)]
                if {p[bits[0]] for p in local} != set(bits):
                    continue
                jordan += 1
                if 2*len(bits)>=n:
                    continue
                proper += 1
                assert len(group) in [factorial(n),factorial(n)//2]
                if n>=5:
                    orb={tuple(p[i] for i in range(3)) for p in group}
                    assert len(orb)==n*(n-1)*(n-2)
                    triples+=1
    return total,primitive,jordan,proper,triples


def canonical_pair_code(q, v, n):
    def rows(rr):
        a=[list(x) for x in rr];j=0
        for col in range(n):
            piv=next((i for i in range(j,len(a)) if a[i][col]),None)
            if piv is None:
                continue
            a[j],a[piv]=a[piv],a[j]
            a[j]=[val*pow(a[j][col],-1,q)%q for val in a[j]]
            for i in range(len(a)):
                if i!=j and a[i][col]:
                    fac=a[i][col];a[i]=[(x-fac*y)%q for x,y in zip(a[i],a[j])]
            j+=1
        return tuple(tuple(x) for x in a[:j])
    return rows(v)


def all_invariant_codes(n, q, group):
    zero=(0,)*n; vectors=list(product(range(q),repeat=n));seen={()};todo=[()]
    orbits={}
    for v in vectors:
        if v not in orbits:
            orb={tuple(v[p[i]] for i in range(n)) for p in group}
            for u in orb:orbits[u]=orb
    while todo:
        basis=todo.pop()
        elements={tuple(sum(c*r[i] for c,r in zip(coeff,basis))%q for i in range(n))
                  for coeff in product(range(q),repeat=len(basis))}
        yield elements
        for v in vectors:
            if v in elements:continue
            nxt=canonical_pair_code(q, [*basis,*orbits[v]], n)
            if nxt not in seen:seen.add(nxt);todo.append(nxt)


def lifted_groups():
    # Each semidirect product acts on n tags with q additive lifts in every fibre.
    # Enumerate all invariant kernel codes, including diagonal codes which can
    # couple lifts. Compare the actual triple fibre orbit to the local premise.
    tested = local_pass = deficient = 0
    for n,q in [(5,2),(6,2),(5,3)]:
        for alternating in [False,True]:
            g=[p for p in permutations(range(n)) if not alternating or not odd(p)]
            for code in all_invariant_codes(n,q,g):
                local_code=[c for c in code if not any(c[2:])]
                has_transitive_inertia={c[0] for c in local_code}==set(range(q))
                # (0,1) may be swapped by supported permutations when using
                # symmetric action. For alternating use a three-point cluster.
                width=3 if alternating else 2
                if alternating:
                    local_code=[c for c in code if not any(c[width:])]
                    has_transitive_inertia={c[0] for c in local_code}==set(range(q))
                # Compute directly the point-orbit in the fibre of tags 0,1,2.
                projected={tuple(c[i] for i in range(3)) for c in code}
                tested+=1
                deficient += len(projected)<q**3
                if has_transitive_inertia and n-width>=2:
                    assert len(projected)==q**3
                    local_pass+=1
    return tested,local_pass,deficient


if __name__=='__main__':
    print('transitive subgroup conjugacy classes, primitive groups, nonsingleton Jordan sets, strict half-size sets, 3-orbits:',transitive_group_checks(),flush=True)
    print('invariant-code imprimitive extensions, transitive-inertia positives, deficient lifts without the premise:',lifted_groups(),flush=True)
