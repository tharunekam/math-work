"""Extract exactly the old edges on which each search-row proof depends.

A pivot of degree at least d has a neighbor outside any d-1 given names.
Names omitted from branching therefore need not be established neighbors.
The generated rows are interpreted by the same Lean checker as ordinary rows.
"""
import argparse
import ctypes
from collections import Counter, defaultdict
import json
from pathlib import Path
from row_certificate import additional, blocking_path, known_edges, render


def edge(i, j):
    return tuple(sorted((i, j), reverse=True))


def used_cycle(vertices):
    return {edge(a, b) for a, b in zip(vertices, vertices[1:] + vertices[:1])}


class Compiler:
    def __init__(self, limit, embeddings=False, fast=False):
        self.limit = limit
        self.fast = fast
        self.lib = None
        if embeddings:
            self.lib = ctypes.CDLL(str(Path(__file__).with_name("marked_embedding.so").resolve()))
            words=ctypes.POINTER(ctypes.c_uint32)
            self.lib.find_row.argtypes=[ctypes.c_int,words,ctypes.POINTER(ctypes.c_int),ctypes.c_int]
            self.lib.register_row.argtypes=[ctypes.c_int,ctypes.c_int,words]
            self.lib.blocking_path.argtypes=[words,ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_int)]
        self.rows = []
        self.needed = []
        self.memo = {}
        self.database = defaultdict(list)
        self.stats = Counter()

    @staticmethod
    def array(n, edges):
        masks=(ctypes.c_uint32 * n)()
        for a,b in edges:
            masks[a] |= 1 << b
            masks[b] |= 1 << a
        return masks

    def contained(self, n, edges):
        if self.lib:
            labels=(ctypes.c_int * n)()
            idx=self.lib.find_row(n,self.array(n,edges),labels,150)
            if idx<0:return None
            k=self.row_order(idx)
            names=list(labels[:k])
            if k==n and names==list(range(n)):return idx
            return {"row":idx,"labels":names}
        for idx in reversed(self.database[n]):
            if self.needed[idx] <= edges:
                return idx
        return None

    def row_order(self, index):
        return self.rows[index][0]

    def guards(self, graph):
        """Optionally certify additional forbidden children of this state."""
        return None

    def visit(self, graph):
        n = len(graph)
        if graph in self.memo:
            return self.memo[graph]
        current = frozenset(known_edges(graph))
        short = self.contained(n, current)
        if short is not None:
            self.stats["reuse"] += 1
            return short
        if self.lib:
            adjacency=(ctypes.c_uint32*n)(*graph)
            path_buffer=(ctypes.c_int*16)()
            def path_between(i,j):
                length=self.lib.blocking_path(adjacency,i,j,path_buffer)
                return tuple(path_buffer[:length]) if length else None
        else:
            def path_between(i,j):
                return blocking_path(graph,i,j)
        guard = self.guards(graph)
        proposals = []
        for i, mask in enumerate(graph):
            minimum = 2 if i < 2 else 3
            degree = mask.bit_count()
            if degree >= minimum:
                continue
            blocked = [j for j in range(n) if (mask >> j) & 1]
            witnesses = {}
            candidates = []
            for j in range(n):
                if j != i and j not in blocked:
                    witness = guard(i, j) if guard is not None else None
                    if witness is None:
                        if self.fast:
                            witness = path_between(i, j)
                        else:
                            ref = self.contained(n, current | {edge(i, j)})
                            witness = ref if ref is not None else path_between(i, j)
                    witnesses[j] = witness
                    if witness is None:
                        candidates.append(j)
            skip = minimum - degree - 1
            candidates.sort(key=lambda j: (graph[j].bit_count(),j))
            omit = candidates[:skip]
            if len(omit) < skip:
                rings = sorted((j for j, w in witnesses.items() if isinstance(w,tuple)),
                               key=lambda j: -len(witnesses[j]))
                omit += rings[:skip-len(omit)]
            seen = sorted(blocked + omit)
            for j in omit:
                del witnesses[j]
            if n < self.limit:
                witnesses[n] = guard(i, n) if guard is not None else None
            cost = sum(w is None for w in witnesses.values())
            score = (cost, sum(len(w) if isinstance(w,tuple) else 0 for w in witnesses.values()),degree-minimum,i)
            proposals.append((score,i,seen,witnesses))
        if not proposals:
            raise ValueError(("counterexample",graph))
        _,i,seen,witnesses=min(proposals,key=lambda p:p[0])
        keep=set()
        actions=[None]*(n+(n<self.limit))
        for j,w in witnesses.items():
            if w is None:
                w = self.visit(additional(graph,i,j))
            if isinstance(w,tuple):
                used = used_cycle(w)
                actions[j]=list(w)
            elif isinstance(w,dict) and "advance" in w:
                ring = w["advance"]
                used = used_cycle(ring)
                actions[j] = w
            elif isinstance(w,dict) and "adjacent_marks" in w:
                used = {edge(0, 1)}
                actions[j] = w
            elif isinstance(w,dict) and "route" in w:
                route = w["route"]
                used = {edge(a, b) for a, b in zip(route, route[1:])}
                actions[j] = w
            elif isinstance(w,dict) and "full_neighbor" in w:
                mark, center, *neighbors = w["full_neighbor"]
                used = {edge(mark, center), *(edge(center, v) for v in neighbors)}
                actions[j] = w
            elif isinstance(w,dict) and "crowd" in w:
                pivot, *neighbors = w["crowd"]
                used = {edge(pivot, v) for v in neighbors}
                actions[j] = w
            elif isinstance(w,dict):
                labels=w["labels"]
                used={edge(labels[a],labels[b]) for a,b in self.needed[w["row"]]}
                actions[j]=w
            else:
                used = self.needed[w]
                actions[j]=w
            keep.update(used - {edge(i,j)})
        assert keep <= current
        found = self.contained(n,keep)
        if found is not None:
            return found
        idx=len(self.rows)
        self.rows.append((n,sorted(keep),i,seen,actions))
        self.needed.append(frozenset(keep))
        if self.lib:
            self.lib.register_row(n,idx,self.array(n,keep))
        else:
            self.database[n]=[v for v in self.database[n] if not keep <= self.needed[v]]
            self.database[n].append(idx)
        self.memo[graph]=idx
        self.stats["removed"] += len(current)-len(keep)
        return idx

    def reachable_from(self, root):
        root_index = root["row"] if isinstance(root, dict) else root
        todo = [root_index]
        used = set()
        while todo:
            idx = todo.pop()
            if idx in used:
                continue
            used.add(idx)
            for action in self.rows[idx][-1]:
                if isinstance(action, int):
                    todo.append(action)
                elif isinstance(action, dict) and "row" in action:
                    todo.append(action["row"])
        ids = sorted(used)
        remap = {old: new for new, old in enumerate(ids)}

        def rename(action):
            if isinstance(action, int):
                return remap[action]
            if isinstance(action, dict) and "row" in action:
                return {**action, "row": remap[action["row"]]}
            return action

        rows = []
        for idx in ids:
            n, edges, pivot, seen, actions = self.rows[idx]
            rows.append((n, edges, pivot, seen, [rename(a) for a in actions]))
        return rows, rename(root)

    def reachable(self, root):
        if isinstance(root, dict):
            row = self.rows[root["row"]]
            assert row[0] == 2 and not row[1]
        return self.reachable_from(root)[0]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound",type=int)
    parser.add_argument("--json",type=Path)
    parser.add_argument("--source",type=Path)
    parser.add_argument("--embeddings",action="store_true")
    parser.add_argument("--fast",action="store_true",help="consider embedded rows only after selecting the pivot")
    args=parser.parse_args()
    compiler=Compiler(args.bound,args.embeddings,args.fast)
    root=compiler.visit((0,0))
    rows=compiler.reachable(root)
    src=render(args.bound,rows)
    if args.source:args.source.write_text(src)
    if args.json:args.json.write_text(json.dumps(rows,separators=(",",":"))+"\n")
    print(json.dumps(dict(bound=args.bound,rows=len(rows),generated=len(compiler.rows),
                          source_bytes=len(src.encode()),**compiler.stats)))

if __name__=="__main__":
    main()
