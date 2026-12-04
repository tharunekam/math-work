"""Compile the local reciprocal equations into layered finite-state automata."""
from collections import defaultdict
from functools import reduce
from math import gcd,lcm


def jump_order(weights):
    """Remove rare prime-power supports first, shrinking the remaining common denominator."""
    from direct_cap import prime_powers
    pending = {abs(b-a) for a,b in weights}
    result = []
    while pending:
        scale=lcm(*pending)
        alternatives=[]
        for m in prime_powers(scale):
            support=sorted(d for d in pending if d%m==0)
            after=lcm(*(pending-set(support)))
            alternatives.append((len(support),-(scale//after),tuple(-d for d in sorted(support,reverse=True)),support))
        if not alternatives:
            return result+sorted(pending)
        chosen=min(alternatives)[-1]
        result.extend(sorted(chosen,reverse=True));pending.difference_update(chosen)
    return result


def local_automaton(weights):
    """Transitions (layer, old residue, sign, new residue) on some path from 0 to 0."""
    if not weights:
        return [],[]
    order=jump_order(weights)
    options=defaultdict(dict)
    for (a,b),w in weights.items():
        options[abs(b-a)][1 if b>a else -1]=w
    suffix=[(0,0,0)]
    for jump in reversed(order):
        vals=[0,*options[jump].values()];g,lo,hi=suffix[-1]
        suffix.append((gcd(g,*vals),lo+min(vals),hi+max(vals)))
    suffix.reverse();layers=[{0}];transitions=[]
    for i,jump in enumerate(order):
        g,lo,hi=suffix[i+1]
        edges=[];states=set()
        for a in layers[-1]:
            for sign,weight in [(0,0),*options[jump].items()]:
                b=a+weight
                if not -hi<=b<=-lo or (g and b%g):continue
                edges.append((a,sign,b));states.add(b)
        layers.append(states);transitions.append(edges)
    viable={0}
    for i in reversed(range(len(order))):
        transitions[i]=[e for e in transitions[i] if e[2] in viable]
        viable={e[0] for e in transitions[i]}
    return order,transitions


if __name__=='__main__':
    from direct_cap import prepare,restrict_group
    from wide_extension import midpoint_candidates
    width,fixed,bulk,outs,ins=prepare();groups,_=midpoint_candidates(outs,ins)
    data=[]
    for p,raw in sorted(groups.items()):
        weights,scale=restrict_group(e for e in raw if outs[e[0]]!=ins[e[1]])
        order,edges=local_automaton(weights)
        if not edges:continue
        counts={0:1}
        for layer in edges:
            nexts=defaultdict(int)
            for a,sg,b in layer:nexts[b]+=counts.get(a,0)
            counts=nexts
        data.append((p,len(order),sum(map(len,edges)),max(map(len,edges)),counts[0]));
    print('groups',len(data),'edges',sum(x[2] for x in data),'worst',sorted(data,key=lambda x:-x[2])[:10]);print('highest local solution count',max(x[4]for x in data))
