"""Intersect the explicit matching and existing elliptic classes over F2."""
import ast
import json
import sys
from pathlib import Path


def echelon(vectors):
    pivots = {}
    for value in vectors:
        while value.bit_length() in pivots:
            value ^= pivots[value.bit_length()]
        if value:
            pivots[value.bit_length()] = value
    return pivots


def annihilator(rows, width):
    pivots = echelon(rows)
    result = []
    for i in range(width):
        if i + 1 in pivots:
            continue
        v = 1 << i
        for h, row in sorted(pivots.items()):
            if (v & row).bit_count() % 2:
                v |= 1 << (h - 1)
        result.append(v)
    assert all((x & y).bit_count() % 2 == 0 for x in rows for y in result)
    return result


def restrict(mask, rows):
    return sum(((mask & row).bit_count() % 2) << i for i, row in enumerate(rows))


def select_new(candidates, known, character_rows):
    chosen = []
    current = [restrict(x, character_rows) for x in known]
    assert len(echelon(current)) == len(known)
    for x in candidates:
        s = restrict(x, character_rows)
        if len(echelon(current + [s])) > len(current):
            chosen.append(x)
            current.append(s)
    return chosen


def analyze(lines):
    def records(tag):
        return [ast.literal_eval(line[len(tag):]) for line in lines if line.startswith(tag)]
    norm, = records('RATIONAL NORM ROWS ')
    old = [41741715008,33152804952,23891443712,58519914048,1745856880,
           18657292016,60263761768,43889197288,55700359040]
    for a in old:
        assert not restrict(a,norm)
    real, = records('REAL ROWS ')
    global_characters, = records('JOINT CHARACTERS ')
    chars = [row[-1] for row in global_characters[1]]
    assert len(echelon(chars)) == global_characters[0] == 29
    assert len(echelon(norm+[a & ((1<<36)-1) for a in chars])) == 36
    assert all(not restrict(a | (1<<(36+i)),chars) for i,a in enumerate(old))
    assert all(restrict(r,old) == o for _,r,o in real)
    loc = records('LOCAL ')
    assert len(loc) == 60
    seen_places = {(p,i,k) for p,i,k,*_ in loc}
    assert len(seen_places) == len(loc)
    results = {}
    for target, expected in [(1,[1,2,304]), (3,[1,4,8,304])]:
        rows_lo,rows_up = list(norm),list(norm)
        partial = []
        for p,i,idx,t,n,columns,older,image in loc:
            if idx != target:
                continue
            for i_old, m_old in enumerate(old):
                b_old=0
                for bit, value in enumerate(columns):
                    if (m_old>>bit)&1:
                        b_old^=value
                assert b_old==older[i_old], (p,i,idx,i_old)
            assert len(columns) == 36 and len(older) == 9 and len(image) == len(echelon(image)) <= t
            local = [restrict(a, columns + older) for a in annihilator(image,n)]
            rows_lo.extend(local)
            if len(image)==t:
                rows_up.extend(local)
            else:
                partial.append([p,i,len(image),t])
        for _,s,t in real:
            rows_lo.append(s+(t<<36))
            rows_up.append(s+(t<<36))
        lr = annihilator([x & ((1<<36)-1) for x in rows_lo],36)
        ur = annihilator([x & ((1<<36)-1) for x in rows_up],36)
        lc = annihilator(rows_lo,45)
        uc = annihilator(rows_up,45)
        known = [i<<36 for i in expected]
        assert all(not restrict(k,rows_lo) for k in known)
        just_match = select_new(lr, known, chars)
        combined = select_new(lc, known, chars)
        results[0 if target==1 else 43] = dict(
            partial_local_images=partial,
            matching_coefficient_lower_basis=lr,matching_coefficient_upper_basis=ur,
            combined_coefficient_lower_basis=lc,combined_coefficient_upper_basis=uc,
            independent_new_pure_matching=just_match,
            independent_new_from_combined_span=combined,
            certified_selmer_lower_dimension=len(known)+len(combined))
    ms = [v['matching_coefficient_lower_basis'] for v in results.values()]
    def span(bs):
        r={0}
        for b in bs:
            r |= {x^b for x in r}
        return r
    common = sorted(span(ms[0]) & span(ms[1]))
    base0 = [old[0],old[1],old[4]^old[5]^old[8]]
    base43 = [old[0],old[2],old[3],old[4]^old[5]^old[8]]
    common_new = [m for m in sorted(common,key=lambda k:(k.bit_count(),k))
                  if m not in (span(base0)|span(base43))]
    return {'norm_rank':len(echelon(norm)), 'global_character_rank':len(echelon(chars)),
            'common_measured_masks':common,'sparsest_new_common_mask':common_new[0],
            'curves':results}


if __name__ == '__main__':
    print(json.dumps(analyze(Path(sys.argv[1]).read_text().splitlines()),indent=2))
