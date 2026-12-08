"""Rational coordinates for the regular triangle and its rotated pair.

The metric is x^2+3y^2. The unit phase of the pair is
((1-3u^2)/(1+3u^2), 2u/(1+3u^2)). The missing phase -1 has only
three internal chords. Circle seeds have two additional rational boundary
positions when their rotation parameter is zero or infinite.
"""
from itertools import combinations, product
from flint import fmpz_mpoly_ctx

CTX = fmpz_mpoly_ctx.get(("u", "v"))
U, V = CTX.gens()
ONE = CTX.constant(1)


def norm(x, y):
    return x*x + 3*y*y


def pair_distance(p, q):
    return norm(p[0]-q[0], p[1]-q[1])


def pin_data():
    base = 1+3*U*U
    a = 1-3*U*U
    pins = [(2*base, 0*U), (-base, -base), (-base, base),
            (2*a, 4*U), (-a-6*U, a-2*U)]
    radii, vectors, axes = [], [], []
    for i in range(5):
        for j in range(i):
            x, y = pins[i][0]-pins[j][0], pins[i][1]-pins[j][1]
            d = norm(x,y)
            if d not in radii:
                radii.append(d)
                vectors.append((x,y))
            axis = (3*y, -x)
            if not any(axis[0]*b == axis[1]*a for a,b in axes):
                axes.append(axis)
    assert len(radii) == 4 and len(axes) == 7
    assert all(norm(*p) == 4*base*base for p in pins)
    return pins, radii, vectors, axes, 2*base


def record_family(chart, boundary=0):
    if chart not in range(27) or boundary not in (-1, 0, 1) or (chart>=20 and boundary):
        raise ValueError("invalid chart or boundary")
    pins, radii, vectors, axes, D = pin_data()
    # A boundary uses the same named-label partition as its parent chart.
    # Any extra coincidence there makes the seed calibrated or axis-aligned;
    # those geometric branches are considered in their own charts.
    if chart < 20:
        i,j = divmod(chart,4)
        a,b = vectors[j]
        E = 1+3*V*V
        S = (E*pins[i][0] + (1-3*V*V)*a - 6*V*b,
             E*pins[i][1] + 2*V*a + (1-3*V*V)*b)
    else:
        E = ONE
        a,b = axes[chart-20]
        S = (a*V,b*V)
    old = [r*E*E for r in radii]
    spokes = [norm(S[0]-E*x,S[1]-E*y) for x,y in pins]
    labels = list(old)
    pin_labels = []
    for s in spokes:
        if s not in labels:
            labels.append(s)
        pin_labels.append(labels.index(s))
    n = len(labels)
    assert n in (7,8)
    if boundary:
        i,j = divmod(chart,4)
        a,b = vectors[j]
        S = (pins[i][0]+boundary*a,pins[i][1]+boundary*b)
        E = ONE
        labels = radii[:]+[None]*(n-4)
        for p,color in zip(pins,pin_labels):
            z = pair_distance(S,p)
            if labels[color] is not None:
                assert labels[color]==z
            labels[color]=z
        assert all(z is not None for z in labels)
    common = [norm(*S)-D*D*E*E, *labels]
    common.extend(b-a for a,b in combinations(labels,2))
    frames = [(0,1,2)] if n==8 else list(combinations(range(5),3))
    for i,j,k in frames:
        A,B = 2*(pins[j][0]-pins[i][0]),6*(pins[j][1]-pins[i][1])
        C,F = 2*(pins[k][0]-pins[i][0]),6*(pins[k][1]-pins[i][1])
        det = A*F-B*C
        T = det*E*E
        denominator = det*E
        L = [h*denominator*denominator for h in labels]
        indexes = [h for h in range(6) if h not in (i,j,k)]
        frame = [(T*x,T*y) for x,y in pins] + [(denominator*S[0],denominator*S[1])]
        for a,b,c in product(range(n),repeat=3):
            first,second = labels[a]-labels[b],labels[a]-labels[c]
            X,Y = first*F-B*second,A*second-first*C
            distances = [norm(X-x,Y-y) for x,y in frame]
            coordsq = norm(X,Y)
            guards = common+[det,coordsq,coordsq-D*D*T*T,distances[5]]
            choices = [[distances[t]-h for h in L] for t in indexes]
            groups = choices if n==8 else []
            if n==7:
                for x in range(3):
                    if indexes[x]<k:
                        guards.extend(choices[x])
                    for y in range(x):
                        groups.append(choices[x]+choices[y]+[distances[indexes[x]]-distances[indexes[y]]])
            yield distances[i]-L[a], guards, groups
