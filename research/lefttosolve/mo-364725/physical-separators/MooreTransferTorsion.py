"""Check arbitrary cyclic torsion using literal triangle and edge boundary entries."""
from itertools import combinations

from RelativeTransferLattice import entry, minor_det


def replay(p):
    assert p >= 2
    bottom = tuple(range(3))
    domain = tuple(range(3, 3+3*p))
    center = domain[-1] + 1
    F = frozenset
    faces = []
    for j, x in enumerate(domain):
        y = domain[(j+1) % len(domain)]
        u, v = bottom[j % 3], bottom[(j+1) % 3]
        faces += [F((x,y,v)), F((x,u,v)), F((center,x,y))]
    assert len(set(faces)) == 9*p
    edges = sorted({F(e) for f in faces for e in combinations(f,2)},
                   key=lambda e: sorted(e))
    base = {F((bottom[t],bottom[(t+1)%3])) for t in range(3)}
    incidence = {e:[i for i,f in enumerate(faces) if e<=f] for e in edges}
    assert all(len(adj)==(p if e in base else 2) for e,adj in incidence.items())
    signs = {0:1}
    tree = []
    while len(signs)<len(faces):
        for e in edges:
            if e in base:
                continue
            i,j=incidence[e]
            if (i in signs)==(j in signs):
                continue
            if j in signs:
                i,j=j,i
            signs[j] = -signs[i]*entry(e,faces[i])*entry(e,faces[j])
            tree.append(e)
            break
        else:
            raise AssertionError('interior dual graph disconnected')
    assert all(abs(sum(signs[i]*entry(e,faces[i]) for i in incidence[e])) ==
               (p if e in base else 0) for e in edges)
    square = [[entry(e,f) for f in faces] for e in tree+[F((0,1))]]
    codim_one = minor_det([row[1:] for row in square[:-1]])
    full = minor_det(square)
    assert abs(codim_one)==1 and abs(full)==p
    print(p,len(edges),len(faces),codim_one,full)


if __name__=='__main__':
    print('p edges triangles unit-subminor full-minor')
    for degree in range(2,13):
        replay(degree)
