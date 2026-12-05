"""Build and replay reverse-unit-propagation trees for W02's unresolved frozen cases."""
import argparse
import hashlib
import json
import time
from collections import defaultdict
from pathlib import Path


def read_inputs(root):
    raw = (root / "formula.cnf").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
    fmt = [tuple(map(int, line.split()[:-1])) for line in raw.splitlines()[1:]]
    assert len(fmt) == 21602
    ledger_file = (root / "ledger.json").read_bytes()
    assert hashlib.sha256(ledger_file).hexdigest() == "10ebcdee9fed98a05c4b9d8b3466a55931128a04b5b65756b536ff330d864c19"
    ledger = json.loads(ledger_file)
    left = set(json.loads((root / "units.json").read_text())["remaining_indices"])
    left.difference_update(row["ledger_index"] for row in json.loads((root / "prior.json").read_text())["entries"])
    assert len(left) == 352
    return fmt, ledger, left


class OriginalFormula:
    def __init__(self, clauses):
        self.clauses = clauses
        self.unit = []
        self.positive = []
        self.pairs = defaultdict(list)
        self.triples = defaultdict(list)
        for i, clause in enumerate(clauses, 1):
            if len(clause) == 1:
                self.unit.append((clause[0], i))
            elif min(clause) > 0:
                self.positive.append((sum(1 << v for v in clause), i))
            elif len(clause) == 2:
                a, b = [-v for v in clause]
                self.pairs[a].append((-b,i))
                self.pairs[b].append((-a,i))
            else:
                assert len(clause) == 3 and max(clause) < 0
                a,b,c = [-v for v in clause]
                for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
                    self.triples[min(x,y),max(x,y)].append((-z,i))

    def propagate(self, cube, branch):
        reason = {}
        red, blue = 0, 0
        reds = []
        queue = [(lit, 0) for lit in branch] + self.unit + [(v, len(self.clauses)+i) for i,v in enumerate(cube,1)]
        cursor = 0
        while True:
            while cursor < len(queue):
                lit, source = queue[cursor]
                cursor += 1
                if lit in reason:
                    continue
                if -lit in reason:
                    return source, reason, 0
                reason[lit] = source
                if lit < 0:
                    blue |= 1 << -lit
                    continue
                red |= 1 << lit
                queue.extend(self.pairs[lit])
                for other in reds:
                    queue.extend(self.triples.get((min(lit,other),max(lit,other)), ()))
                reds.append(lit)
            best = 0
            best_size = 1000
            for mask, idx in self.positive:
                if mask & red:
                    continue
                rem = mask & ~blue
                count = rem.bit_count()
                if not count:
                    return idx, reason, 0
                if count == 1:
                    queue.append((rem.bit_length()-1, idx))
                elif count < best_size:
                    best, best_size = rem, count
            if cursor == len(queue):
                return None, reason, best

    def proof(self, cube, depth, node_limit):
        inputs = self.clauses + [(v,) for v in cube]
        steps = []
        nodes = 0

        def learn(branch, hints):
            conclusion = [-v for v in branch]
            steps.append([conclusion, hints])
            return len(inputs) + len(steps)

        def visit(branch, remaining):
            nonlocal nodes
            nodes += 1
            if nodes > node_limit:
                return None
            conflict, reasons, choices = self.propagate(cube, branch)
            if conflict is not None:
                assert conflict > 0
                hints, emitted = [], set()
                def emit(idx, conclusion=None):
                    if not idx or idx in emitted:
                        return
                    for lit in inputs[idx-1]:
                        if lit != conclusion:
                            emit(reasons[-lit], -lit)
                    emitted.add(idx)
                    hints.append(idx)
                emit(conflict)
                return learn(branch, hints)
            if not remaining or not choices:
                return None
            v = (choices & -choices).bit_length()-1
            yes = visit(branch+[v], remaining-1)
            if yes is None:
                return None
            no = visit(branch+[-v], remaining-1)
            return None if no is None else learn(branch, [yes,no])

        end = visit([],depth)
        return (steps if end is not None else None), nodes


def replay(clauses, cube, steps):
    db = list(clauses) + [(v,) for v in cube]
    for conclusion, hints in steps:
        truth = set(-v for v in conclusion)
        assert not any(-v in truth for v in truth)
        for i, h in enumerate(hints):
            assert 1 <= h <= len(db)
            c = db[h-1]
            assert not any(v in truth for v in c)
            left = [v for v in c if -v not in truth]
            if not left:
                assert i == len(hints)-1
                break
            assert len(left) == 1
            truth.add(left[0])
        else:
            raise ValueError("hint list never reached a contradiction")
        db.append(tuple(conclusion))
    assert steps and steps[-1][0] == []


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--root",type=Path,default=Path("."))
    p.add_argument("--depth",type=int,default=3)
    p.add_argument("--nodes",type=int,default=31)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--limit",type=int,default=352)
    args=p.parse_args()
    raw,ledger,left=read_inputs(args.root)
    solver=OriginalFormula(raw)
    args.out.mkdir(exist_ok=True,parents=True)
    started=time.monotonic(); solved=0; seen=0
    for k in sorted(left,key=lambda i:(-len(ledger[i]["cube"]),i))[:args.limit]:
        target=args.out / ("case-%03d.json"%k)
        if target.exists():
            continue
        cube=ledger[k]["cube"]
        result,nodes=solver.proof(cube,args.depth,args.nodes)
        seen+=1
        if result is not None:
            replay(raw,cube,result)
            target.write_text(json.dumps({"ledger_index":k,"cube":cube,"original_clauses":len(raw),"steps":result},separators=(",",":"))+"\n")
            solved+=1
            print("proved",k,len(result),"steps",sum(len(h) for _,h in result),"hints",flush=True)
    print("complete",seen,"previously unresolved visited",solved,"newly proved",round(time.monotonic()-started,3),"seconds",flush=True)


if __name__=="__main__":
    main()
