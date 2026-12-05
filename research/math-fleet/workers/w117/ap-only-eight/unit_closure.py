"""Build candidate- and clause-indexed unit propagation for a fixed signed CNF."""
from collections import defaultdict, deque

def closure_for(base):
    incidence = defaultdict(list)
    for cid,clause in enumerate(base,1):
        for literal in clause: incidence[literal].append(cid)

    def unit_closure(assumptions):
        facts = set()
        queue = deque((v,0) for v in assumptions)
        queue.extend((c[0],i) for i,c in enumerate(base,1) if len(c) == 1)
        while queue:
            literal,reason = queue.popleft()
            if literal in facts: continue
            if -literal in facts: return facts,reason
            facts.add(literal)
            for i in incidence[-literal]:
                clause = base[i-1]
                if any(v in facts for v in clause): continue
                left = [v for v in clause if -v not in facts]
                if not left: return facts,i
                if len(left)==1: queue.append((left[0],i))
        for clause in base:
            if not any(v in facts for v in clause):
                assert sum(-v not in facts for v in clause) >= 2
        return facts,None
    return unit_closure
