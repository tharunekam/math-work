from itertools import combinations

def first(predicate, lower):
    """Return the first admissible integer for an increasing Boolean predicate."""
    if predicate(lower):
        return lower
    upper = max(2, lower + 1)
    while not predicate(upper):
        upper *= 2
    while upper > lower + 1:
        middle = (upper + lower) // 2
        if predicate(middle):
            upper = middle
        else:
            lower = middle
    return upper

def intervals(cap, triples=None):
    """Yield all (u,v,w,a,first_b,past_last_b) allowed by reciprocal bounds."""
    if triples is None:
        triples = combinations(range(1, cap + 1), 3)
    for u, v, w in triples:
        S = u + v + w
        T = u*v + u*w + v*w
        P = u*v*w
        H = T*T - 4*S*P
        if H <= 0:
            continue
        first_a = 4*P // H + 1
        def at_equal_reciprocals(a):
            return (((H*a - 12*P)*a - 6*T)*a - 4*S)*a - 3
        past_last_a = first(lambda a: at_equal_reciprocals(a) >= 0, first_a)
        for a in range(first_a, past_last_a):
            def at_zero(b):
                return ((H*a - 4*P)*a*b - 4*P*a*a - 2*T*a)*b + 1
            def at_second_reciprocal(b):
                return (T*a*b*b - 2*b - a)**2 - 4*b*(S*a*b + b + 2*a)*(P*a*b*b + 1)
            first_b = first(lambda b: at_zero(b) > 0, a + 1)
            past_last_b = first(lambda b: at_second_reciprocal(b) >= 0, first_b)
            if first_b < past_last_b:
                yield u, v, w, a, first_b, past_last_b
