"""Rank and mixed-quartet exclusions for the entire six-plus-seven input."""
from collections import Counter, defaultdict
from itertools import product
from thirteen_multi_algebra import rows, graph, angular_coordinates, model, unary, test
from thirteen_multi_algebra import x, y, z, trigpoly, possible
from thirteen_two_eleven import hall, substitute
from thirteen_cross_gram import conditions, options, determinant
from thirteen_six_seven_fibers import projection, boxes
import thirteen_path_three as pivots
import thirteen_path_projected as proj

def double_angle(raw, index):
    out = {}
    for t,G in raw.items():
        accum = Counter()
        for (i,j,k),value in G.items():
            u = (i+2*j,k) if index==1 else (i+2*k,j)
            if any(u) and next(a for a in u if a)<0:
                u=tuple(-a for a in u)
            accum[u] += value
        out[t] = {u:value for u,value in accum.items() if value}
    return out

def rank_branches(r, raw, angle_count):
    groups = defaultdict(list)
    for t,expr in raw.items():
        groups[tuple(sorted(expr.items()))].append(t)
    occurrences = list(groups.values())
    choices = [range(max(r[t][0] for t in group), min(r[t][1] for t in group)+1)
               for group in occurrences]
    check = unary if angle_count == 1 else test
    cap = 16 if angle_count == 1 else 4
    totals = Counter()
    for assignment in product(*choices):
        ranks = dict(r)
        for rank,group in zip(assignment,occurrences):
            for t in group:
                ranks[t] = (rank,rank)
        eqs = model(ranks,raw)
        if eqs is None or check(eqs)==[]:
            totals['rank'] += 1
            continue
        seen = set(eqs)
        for count,_,_,opts in options(ranks,raw):
            if count>cap:
                break
            row = tuple(sorted({determinant(s) for s in product(*opts)}))
            if () in row or row in seen:
                continue
            eqs.append(row)
            seen.add(row)
            if check(eqs)==[]:
                break
        assert check(eqs)==[]
        totals['mixed'] += 1
    return totals

def run():
    pivots.trigpoly=trigpoly
    proj.trigpoly=trigpoly
    proj.possible=possible
    counts, assigned, box_counts=Counter(),Counter(),Counter()
    unresolved=[]
    shapes=set()
    doubling_row={(((0,0,1),2),((2,0,0),-2)),(((0,1,0),2),((2,0,0),-2))}
    for J,K,b,r,size in rows('thirteen_six_seven_ranks.txt'):
        assert size==(6,7)
        shapes.add((J,K))
        word=''.join(map(str,b))
        angle_count=len(set(b)-{0})
        raw=angular_coordinates(J,K,b)
        eqs=model(r,raw)
        if eqs is None:
            counts['incompatible']+=1
            continue
        if angle_count==3:
            arcs=graph(J,K)[3]
            pairs={tuple(sorted(b[j] for j in U)) for t,U in arcs if len(U)==2 and r[t]==(3,3)}
            if pairs:
                assert pairs in [{(1,1)},{(1,2)}]
                raw=substitute(raw,next(iter(pairs)))
                angle_count=2
                eqs=model(r,raw)
                if eqs is None:
                    counts['incompatible angular sum']+=1
                    continue
            else:
                pivot=pivots.find(eqs)
                if pivot is not None:
                    _,pivot_row,branches=pivot
                    if set(branches)=={(x,3*y*z-1,z-y),(x,y*z-1,-y-z)}:
                        pivot_var=x
                    elif set(branches)=={(z,3*y*y+1,-2*y),(z,y*y-1,-2*y)}:
                        pivot_var=z
                    else:
                        pivot_var=None
                    if pivot_var is not None and proj.check(pivot_var,[v for v in eqs if v!=pivot_row])==[]:
                        counts['rational pivot']+=1
                        continue
                if any(set(row)==doubling_row for row in eqs):
                    for index in (1,2):
                        reduced=double_angle(raw,index)
                        other=model(r,reduced)
                        if other is not None:
                            assert test(other+hall(r,reduced)+conditions(r,reduced,1))==[]
                    counts['two angular doublings']+=1
                    continue
                roots=projection(eqs)
                assert len(roots)==1 and next(iter(roots)).degree()==36
                stats, undecided=boxes(raw,r,roots)
                assert not undecided
                box_counts.update(stats)
                counts['three-angle boxes']+=1
                continue
        check=unary if angle_count==1 else test
        assert angle_count in (1,2)
        if check(eqs)==[]:
            counts['fixed ranks']+=1
            continue
        eqs+=hall(r,raw)
        if check(eqs)==[]:
            counts['rank pigeonhole']+=1
            continue
        eqs+=conditions(r,raw,1)
        if check(eqs)==[]:
            counts['singleton mixed ranks']+=1
            continue
        # Exact partial frontier; these are deliberately left unresolved by this screen.
        if K==(0,3) and (J in [(0,3),(0,1,2,3)] and word in
            ['1101101101110','2202202202220'] or J==(0,1,2,3) and word=='2202201101110'):
            unresolved.append((J,K,word))
            counts['unresolved']+=1
            continue
        assigned.update(rank_branches(r,raw,angle_count))
        counts['all internal rank assignments']+=1
    for key in sorted(unresolved):
        print('unresolved',*key)
    print('word tests',dict(counts))
    print('rank branches',dict(assigned),'ternary fibers',dict(box_counts))
    print('hull graphs',len(shapes),'unresolved',len({(j,k) for j,k,w in unresolved}))
    assert len(shapes)==23 and sum(counts.values())==243 and len(unresolved)==5
    assert len({(j,k) for j,k,w in unresolved})==2

if __name__=='__main__':
    run()
