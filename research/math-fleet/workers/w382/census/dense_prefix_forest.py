"""Emit bounded kernel reductions for the fixed 45-site prefix classifier."""
from rank20_kernel import score_twenty

def prefix_forest(pop,key,words,cap,caps,budget=1800,terminal_cost=1):
    n=45
    third=[[(sum(1<<(j-d*k) for k in range(3)),1<<(j+d))
            for d in range(1,min(j//2,44-j)+1)] for j in range(n)]
    def advance(chosen,j,banned):
        for test,drop in third[j]:
            if chosen&test==test:
                banned |= drop
        return banned
    initial=0
    for j in range(12):
        if key&(1<<j):
            initial=advance(key,j,initial)
    visited_words=[]
    visited=0
    def search(j,past,banned,want):
        nonlocal visited
        visited+=1
        if want==0:
            visited_words.append(past)
            return terminal_cost,None
        length=n-j
        free=((1<<length)-1) ^ ((banned>>j)&((1<<length)-1))
        if not length or caps[length]<want or score_twenty(length,free,cap)<want:
            return 1,None
        off=(j+1,past,banned,want)
        total,off_tree=search(*off)
        kids=[(off,off_tree)]
        if not banned&(1<<j):
            chosen=past|(1<<j)
            on=(j+1,chosen,advance(chosen,j,banned),want-1)
            on_size,on_tree=search(*on)
            total+=on_size
            kids.append((on,on_tree))
        total+=1
        return total,kids if total>budget else None
    root=(12,key,initial,pop-key.bit_count())
    total,tree=search(*root)
    assert sorted(visited_words)==words
    return root,tree,visited

def lean_forest(state,tree,predicate,tag,lines):
    j,past,banned,need=state
    statement=(f"AvailabilityCatalogue.classify shortScore {predicate} Front.rows {45-j} "
               f"{j} {past} {banned} {past} {need} = true")
    if tree is None:
        proof="by decide +kernel"
    else:
        kids=[lean_forest(st,sub,predicate,tag,lines) for st,sub in tree]
        args=(f"(score := shortScore) (accept := {predicate}) (table := Front.rows) "
              f"(left := {44-j}) (point := {j}) (prior := {past}) (banned := {banned}) "
              f"(code := {past}) (need := {need-1})")
        proof=(f"AvailabilityCatalogue.classify_split {args} {kids[0]} {kids[1]}"
               if len(kids)==2 else f"AvailabilityCatalogue.classify_blocked {args} (by decide +kernel) {kids[0]}")
    name=f"tree{tag}x{len(lines):04}"
    lines.append(f"private theorem {name} : {statement} := {proof}")
    return name
