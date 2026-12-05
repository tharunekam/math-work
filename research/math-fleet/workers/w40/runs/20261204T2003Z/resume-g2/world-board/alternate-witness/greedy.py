"""Choose a physically executable prefix by freshly enabled literals and present-day per-world needs."""
import heapq
from slice import FULL,force


def prefix(rows,seed,goal_masks,prefix_length,kind):
    board=seed.copy()
    guided=[{} for _ in rows]
    global_goals=[0]*len(seed)
    adjacency=[[] for _ in range(len(seed)//2)]
    for (j,l),m in goal_masks.items():
        guided[j][l]=m
        global_goals[l]|=m
    for j,c in enumerate(rows):
        for atom in set(x//2 for x in c):
            adjacency[atom].append(j)
    active=FULL
    for i in range(0,len(board),2):active &= ~(board[i]&board[i+1])
    scores=[0]*len(rows)
    versions=[0]*len(rows)
    heap=[]
    def score(j):
        c=rows[j]
        own=guided[j]
        out=force(c,board,active)
        if not any(out):return 0
        total=goal=universal=pending=0
        closed=0
        for l,effect in zip(c,out,strict=True):
            f=effect & ~board[l]
            if f:
                total+=f.bit_count()
                universal+=(f&global_goals[l]).bit_count()
                goal+=(f&own.get(l,0)).bit_count()
                closed|=f&board[l^1]
            if l in own:
                pending+=(own[l] & active & ~board[l]).bit_count()
        if total==0:return 0
        ready=128*goal//max(1,pending)
        if kind=='parallel':
            return (goal*9+universal*3+total+40*closed.bit_count())*(72+ready)
        if kind=='consolidate':
            return (goal*6+universal*2+total+18*closed.bit_count())*(12+ready)**2
        return (goal*3+universal*9+total+80*closed.bit_count())*(110+ready)
    def update(j):
        s=score(j)
        if s==scores[j]:return
        versions[j]+=1;scores[j]=s
        if s:heapq.heappush(heap,(-s,j,versions[j]))
    def rebuild():
        heap.clear()
        for j in range(len(rows)):
            s=score(j);scores[j]=s;versions[j]+=1
            if s:heap.append((-s,j,versions[j]))
        heapq.heapify(heap)
    rebuild()
    path=[];snapshots=[]
    last_active=active.bit_count()
    while active and len(path)<prefix_length:
        if not heap:
            rebuild()
            if not heap:raise RuntimeError('fresh-fact greedy plan saturated without closure')
        old,j,v=heapq.heappop(heap)
        if v!=versions[j]:continue
        actual=score(j)
        if actual!=-old:
            scores[j]=actual;versions[j]+=1
            if actual:heapq.heappush(heap,(-actual,j,versions[j]))
            continue
        c=rows[j]
        out=force(c,board,active)
        changed=set()
        for l,m in zip(c,out,strict=True):
            fresh=m & ~board[l]
            if fresh:
                board[l]|=fresh
                changed.update(adjacency[l//2])
        assert changed
        for l in c:active &= ~(board[l]&board[l^1])
        path.append(j)
        remaining=active.bit_count()
        if len(path)%1000==0:snapshots.append([len(path),remaining])
        if len(path)%1200==0 or remaining*100<last_active*85:
            rebuild();last_active=remaining
        else:
            for nearby in changed:update(nearby)
        if len(heap)>60000:
            heap[:]=[(-s,j,versions[j]) for j,s in enumerate(scores) if s];heapq.heapify(heap)
    return path,snapshots
