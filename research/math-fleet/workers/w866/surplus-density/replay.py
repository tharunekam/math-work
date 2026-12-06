"""Replay all 100000 residue classes in the large-Singer endpoint inequalities."""
import json

D = 100000
FIRST = 10000000
def margins(p):
    M = p*p+p+1
    removed = (15001*M)//(10000*(p+1))
    assert removed == (15001*p)//10000
    top = p*p-(50003*p)//D
    width = p//D
    return (top-width+1-(M-removed),
            (D*p-25001)**2-D**2*top,
            2*D*width-p,
            top-width-(p-1)**2)
# For p = FIRST + r + k*D the floor terms increase by integer multiples.
# Expanding each expression gives these exact increments at every k.
increments = (6, D**2, D, 149996)
minimum = [None]*4
for r in range(D):
    p = FIRST+r
    point = margins(p)
    after = margins(p+D)
    assert tuple(y-x for x,y in zip(point,after)) == increments
    assert all(t>=0 for t in point)
    for i,t in enumerate(point):
        if minimum[i] is None or t < minimum[i][0]:
            minimum[i] = (t,p)
names = ["first_minus_seed","squared_sqrt_margin","width_scale_minus_order","lower_minus_previous_square"]
print(json.dumps({"first_order":FIRST,"modulus":D,"residue_classes":D,
  "surplus_numerator":125001,"surplus_denominator":100000,
  "margins":{n:{"minimum":t,"at_order":p,"increase_per_period":v}
             for n,(t,p),v in zip(names,minimum,increments)},"outcome":"passed"},indent=2))
