"""Exact component inventory subsets filtered by their diagonal color capacities."""

from colors import diagonal_obstruction
from component_fits import largest_fitting_label


def inventories(labels, target):
    if target < 0:
        return
    suffix = [0] * (len(labels)+1)
    suffix[-1] = 1
    for i in range(len(labels)-1,-1,-1):
        k = labels[i]
        suffix[i] = suffix[i+1] | (suffix[i+1] << (k*(k+1)))
    def visit(i, left, chosen):
        if left < 0 or not (suffix[i] >> left) & 1:
            return
        if left == 0:
            yield tuple(chosen)
            return
        k = labels[i]
        yield from visit(i+1, left, chosen)
        chosen.append(k)
        yield from visit(i+1, left-k*(k+1), chosen)
        chosen.pop()
    yield from visit(0, target, [])


def colored_inventory_obstruction(regions, labels, optional_limit=20, moduli=(3,4,5,6,7,8,9,10,11)):
    """Skip large pools. In checked regions a surviving subset gives no exclusion."""
    limits = [largest_fitting_label(r) for r in regions]
    if labels and max(limits,default=0) < max(labels):
        return None  # The geometric fit test already handles this case.
    for i,(region,limit) in enumerate(zip(regions,limits)):
        other = max((v for j,v in enumerate(limits) if j!=i),default=0)
        required = sorted(k for k in labels if k>other)
        optional = sorted(k for k in labels if k<=min(limit,other))
        area = sum(w*h for _,_,w,h in region)
        if len(optional)>optional_limit:
            continue
        target = area - sum(k*(k+1) for k in required)
        n = 0
        examples = []
        for subset in inventories(optional,target):
            n += 1
            inventory = tuple(required)+subset
            obstruction = diagonal_obstruction([region], inventory, moduli)
            if obstruction is None:
                break
            if len(examples) < 4:
                examples.append(dict(labels=sorted(inventory), **obstruction))
        else:
            if n:
                return dict(kind="all exact-area inventories violate colors", region=i,
                            area=area, limit=limit, tested_inventories=n, examples=examples)
    return None
