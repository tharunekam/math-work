"""Minimize union of retained visit supports across the 17,329 independent worlds."""
from array import array


def indices(mask):
    while mask:
        bit=mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


N=17329


def share_visits(rows,seed,tape,history,individual,window):
    """Coordinate descent on the exact count of globally distinct required visits."""
    import random
    # A zero location is a seed; other entries encode the original producer plus one.
    producer=[array('H',[0])*N for _ in seed]
    available=seed.copy()
    options=[list(dict.fromkeys(vals)) for vals in zip(*individual.values(),strict=True)]
    for pos,j,items in history:
        for i,mask in items:
            lit=rows[j][i];dst=producer[lit];available[lit]|=mask
            for w in indices(mask):
                dst[w]=pos+1
        for i,mask in items:
            lit=rows[j][i]
            for w in indices(mask & available[lit^1]):
                alts=options[w]
                if len(alts)<18 and lit//2 not in alts:
                    alts.append(lit//2)
    def support(w,var):
        todo=[2*var,2*var+1]
        facts=set(todo)
        positions=set()
        while todo:
            lit=todo.pop()
            p=producer[lit][w]
            if p==0:
                assert seed[lit]&(1<<w), (w,lit)
                continue
            pos=p-1
            positions.add(pos)
            for other in rows[tape[pos]]:
                prev=other^1
                if other!=lit and prev not in facts:
                    facts.add(prev);todo.append(prev)
        return array('H',sorted(positions))
    # Identical event sets correspond to an identical global objective for a world.
    possible=[]
    chosen=[]
    uses=[0]*len(tape)
    for w,vs in enumerate(options):
        start=individual['first'][w]
        initial=support(w,start)
        distinct={initial.tobytes()}
        choices=[(start,initial)]
        for var in vs:
            if var==start:continue
            path=support(w,var);key=path.tobytes()
            if key not in distinct:
                distinct.add(key);choices.append((var,path))
        for v in initial:uses[v]+=1
        possible.append(choices);chosen.append(0)
    orders=[i for i,choices in enumerate(possible) if len(choices)>1]
    meta=dict(variable_worlds=len(orders),alternatives=sum(len(x)-1 for x in possible),window=window,
              initial_retained=sum(bool(n) for n in uses),sweeps=[])
    for epoch in range(12):
        order=orders.copy()
        random.Random(107+epoch).shuffle(order)
        switches=0
        for w in order:
            choices=possible[w];idx=chosen[w]
            for p in choices[idx][1]:uses[p]-=1
            def score(path):
                added=0;rarity=0
                for p in path:
                    n=uses[p]
                    if n==0:added+=1
                    rarity+=256//(1+n)
                return added,rarity,len(path)
            winner=idx;value=score(choices[idx][1])
            for k,(_,path) in enumerate(choices):
                if k==idx:continue
                s=score(path)
                if s<value:value=s;winner=k
            switches+=int(winner!=idx)
            chosen[w]=winner
            for p in choices[winner][1]:uses[p]+=1
        size=sum(bool(n) for n in uses)
        meta['sweeps'].append(dict(epoch=epoch,switches=switches,retained=size))
        print('COORDINATE',epoch,len(orders),size,switches,flush=True)
        if switches==0:break
    meta['predicted']=sum(bool(n) for n in uses)
    return [opts[k][0] for opts,k in zip(possible,chosen,strict=True)],meta


