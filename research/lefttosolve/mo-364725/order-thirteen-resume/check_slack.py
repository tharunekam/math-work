from itertools import combinations, product

# Exhaust all relevant nonnegative integer counts; independent of Lean.
covered_cases = exceptional_cases = 0
for n, out, covered, incidences in product(range(14), range(14), range(14), range(27)):
    if not (4 + out <= n and covered <= out and 16 <= incidences <= 2*covered):
        continue
    assert 8 <= covered <= out <= 9
    extra = n - 9
    if covered == out:
        covered_cases += 1
        assert incidences + 2*extra > 2*out
    else:
        exceptional_cases += 1
        assert (n, out, covered, incidences, extra) == (13, 9, 8, 16, 4)
profiles = []
for n,a,c,s in product(range(14), repeat=4):
    if s and n == a+s+c and a >= 2*s and c >= 2*s and 6*(a-s) <= a*(a-1) and 6*(c-s) <= c*(c-1):
        assert s == 2 or (n,a,c,s) == (13,6,6,1)
        profiles.append((n,a,c,s))
# Independently test Johnson clique dichotomy for 6 distinct r-sets on 8 labels.
# Build cliques recursively rather than materializing all six-subsets.
cliques = 0
for r in range(1,8):
    sets = [frozenset(s) for s in combinations(range(8),r)]
    adj = [{j for j in range(i+1,len(sets)) if len(sets[i]&sets[j]) == r-1} for i in range(len(sets))]
    def walk(prefix, options):
        global cliques
        if len(prefix) == 6:
            fam = [sets[i] for i in prefix]
            assert len(set.intersection(*map(set,fam))) == r-1 or len(set.union(*map(set,fam))) == r+1
            cliques += 1
            return
        for j in sorted(options):
            walk(prefix+[j],options&adj[j])
    walk([],set(range(len(sets))))
print('covered slack cases:',covered_cases,'exceptional slack cases:',exceptional_cases)
print('cubic label profiles:',profiles)
print('six-set Johnson cliques checked:',cliques)
print('PASS: exact finite corroboration, not kernel or unrestricted verification')
