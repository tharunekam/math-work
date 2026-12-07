"""Necessary geometric fit and exact area conditions on disconnected free regions."""

def largest_fitting_label(region):
    """Largest k whose k by k+1 rectangle fits in this skyline component."""
    best = 0
    stack = []
    end = region[-1][0] + region[-1][2]
    for x, _, _, height in [*region, (end, 0, 0, 0)]:
        start = x
        while stack and stack[-1][1] > height:
            left, available_height = stack.pop()
            width = x-left
            k = min(width, available_height) - (width == available_height)
            best = max(best, k)
            start = left
        if height and (not stack or height > stack[-1][1]):
            stack.append((start, height))
    return best


def fit_area_obstruction(components, labels):
    limits = [largest_fitting_label(r) for r in components]
    areas = [sum(w*h for _, _, w, h in r) for r in components]
    labels = sorted(labels)
    if labels and max(limits, default=0) < labels[-1]:
        return dict(kind="unplaceable", label=labels[-1], region_limits=limits)
    for i, (limit, area) in enumerate(zip(limits, areas)):
        other = max((v for j,v in enumerate(limits) if j != i), default=0)
        compulsory = sum(k*(k+1) for k in labels if k > other)
        target = area-compulsory
        if target < 0:
            return dict(kind="compulsory area", region=i, area=area, compulsory=compulsory)
        bits = 1
        for k in labels:
            if k <= min(limit, other):
                bits |= bits << (k*(k+1))
        if not (bits >> target) & 1:
            return dict(kind="area subset", region=i, area=area, limit=limit,
                        compulsory=compulsory, optional_limit=min(limit, other))
    return None


def self_test():
    import itertools
    for depths in itertools.product(range(4), repeat=4):
        runs = [(x, 5-h, 1, h) for x,h in enumerate(depths)]
        brute = 0
        for a in range(4):
            for b in range(a+1,5):
                w, h = b-a, min(depths[a:b])
                for k in range(1,5):
                    if (w >= k and h >= k+1) or (w >= k+1 and h >= k):
                        brute = max(brute,k)
        assert largest_fitting_label(runs) == brute
    # Two disconnected regions, two distinct labels. Every label must occur once.
    assert fit_area_obstruction([[(0,0,2,1)], [(0,0,3,2)]], (1,2)) is None
    assert fit_area_obstruction([[(0,0,8,1)]], (1,2))["kind"] == "unplaceable"


if __name__ == "__main__":
    self_test()
    print("All 256 four-column fit limits and two finite inventories verified.")
