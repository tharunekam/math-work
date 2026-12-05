"""Replay both finite certificate calculi and emit ordinary Lean proof terms."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

NS = "Erdos142Interval90.Stability"
FLAGS = "set_option maxHeartbeats 0\nset_option maxRecDepth 65536\n"
PAGE = 24


def finset(xs):
    result = "(∅ : Finset ℕ)"
    for x in reversed(xs):
        result = f"(insert {x} {result})"
    return result


def header(modules):
    return "".join(f"import {m}\n" for m in sorted(set(modules))) + f"\nnamespace {NS}\n{FLAGS}\n"


class Export:
    def __init__(self, archive, expected, dest):
        raw = gzip.decompress(archive.read_bytes())
        proof = json.loads(raw)
        assert hashlib.sha256(raw).hexdigest() == expected["sha256"]
        self.k, self.bound = proof["radius"], proof["upper"]
        assert (self.k, self.bound) == (expected["radius"], expected["upper"])
        self.w = proof["witness"]
        self.ext = proof["external"]
        assert sorted(self.w + self.ext) == list(range(90)) and len(self.w) == 40
        original = set(self.w)
        self.rows = []
        for d in range(1, 30):
            for a in range(90-3*d):
                r = [a+i*d for i in range(4)]
                w = [p for p in r if p in original]
                new = {p for p in r if p not in original}
                assert new
                self.rows.append((32*(a+1)+d, w, new))
        self.clauses = proof["physical"]
        self.cover = proof["cardinality"]
        self.dest = dest
        self.order = []
        self.modules = {}
        self.clause_names = {}
        self.covers = []
        self.used = set()

    def commit(self, module, imports, lines):
        (self.dest / (module+".lean")).write_text(header(imports)+"\n\n".join(lines)+f"\nend {NS}\n")
        self.order.append(module)
        self.modules[module] = sorted(set(imports))

    def validate_clause(self, ids, chosen, ignored):
        answer = []
        for i in ids:
            assert isinstance(i,int) and 0 <= i < len(self.rows)
            code, old, new = self.rows[i]
            assert new <= chosen and set(old).isdisjoint(ignored)
            answer.append((code, old))
        return answer

    def clause(self, idx):
        mask, tree = self.clauses[idx]
        chosen = {self.ext[j] for j in range(50) if (mask>>j)&1}
        assert mask < (1<<50)
        fixed = finset(sorted(x+1 for x in chosen))
        lines = []
        def walk(t, ignored, left, public=False):
            previous = finset([x+1 for x in ignored])
            label = t[0]
            if label == 0:
                assert len(t) == 2
                (r, old), = self.validate_clause(t[1:], chosen, ignored)
                assert not old
                body = f"empty_row (c := {r}) (by decide +kernel)"
            elif label == 1:
                packed = self.validate_clause(t[1:], chosen, ignored)
                all_old = [x for _, old in packed for x in old]
                assert len(packed) == left+1 and len(set(all_old)) == len(all_old)
                body = f"matching (rows := {[r for r,_ in packed]}) (by decide +kernel)"
            else:
                assert label == 2 and left > 0
                (r, old), = self.validate_clause(t[1:2], chosen, ignored)
                assert len(t) == len(old)+2 and 1 <= len(old) <= 3
                sub = [walk(c, [x,*ignored], left-1) for x,c in zip(old,t[2:])]
                fun = ["one","two","three"][len(old)-1]
                args = " ".join(f"({key} := {x+1})" for key,x in zip("xyz",old))
                body = f"{fun} (c := {r}) {args} (by decide +kernel) " + " ".join(sub)
            stem = f"rad{self.k}Clause{idx}"
            name = stem if public else stem+f"Cell{len(lines)}"
            visibility = "" if public else "private "
            lines.append(f"{visibility}theorem {name} : Impossible {left} {fixed} {previous} :=\n  {body}")
            return name
        root = walk(tree,[],self.k,True)
        return root, lines

    def audit_cover(self, tree, yes, no):
        tag = tree[0]
        if tag == 2:
            _,j,on,off = tree
            assert 0 <= j < 50 and j not in yes|no
            self.audit_cover(on,yes|{j},no)
            self.audit_cover(off,yes,no|{j})
            return
        def validate(reason, permitted):
            assert 0 <= reason < len(self.clauses)
            code = self.clauses[reason][0]
            assert code & sum(1<<i for i in permitted) == code
            self.used.add(reason)
        if tag == 0:
            validate(tree[1],yes)
        else:
            assert tag == 1 and len(tree) == 2
            blocked = set(no)
            for j,r in tree[1]:
                assert 0 <= j < 50 and j not in yes
                validate(r,yes|{j})
                blocked.add(j)
            assert 50-len(blocked) <= self.bound

    def render(self):
        self.audit_cover(self.cover,set(),set())
        ids = sorted(self.used)
        for pos in range(0,len(ids),PAGE):
            module = f"W90R{self.k}Clauses{pos//PAGE:04}"
            lines = []
            for idx in ids[pos:pos+PAGE]:
                root, decls = self.clause(idx)
                self.clause_names[idx] = root,module
                lines += decls
            self.commit(module, ["WindowPacking"], lines)
        def walk(t, yes, no):
            imports = {"WitnessCover"}
            fixed = finset([self.ext[i]+1 for i in yes])
            denied = finset([self.ext[i]+1 for i in no])
            if t[0] == 2:
                _,x,on,off = t
                a,ma = walk(on,[x,*yes],no)
                b,mb = walk(off,yes,[x,*no])
                imports.update([ma,mb])
                body=f"decide_site (x := {self.ext[x]+1}) {a} {b}"
            elif t[0] == 0:
                decl,mod = self.clause_names[t[1]]
                imports.add(mod)
                body=f"cut {decl} (by decide +kernel)"
            else:
                entries = [self.ext[x]+1 for x,_ in t[1]]
                proof="(bans_nil _ _)"
                for (x,idx), physical in reversed(list(zip(t[1],entries))):
                    decl,mod=self.clause_names[idx]
                    imports.add(mod)
                    reason=f"(rule (x := {physical}) {decl} (by decide +kernel))"
                    proof=f"(bans_cons {reason}\n    {proof})"
                body=f"tip (entries := {entries})\n    {proof} (by decide +kernel)"
            j=len(self.covers)
            module=f"W90R{self.k}Cover{j//PAGE:04}"
            name=f"rad{self.k}Outside{j}"
            text=f"theorem {name} : OutsideBound {self.k} {self.bound} {fixed} {denied} :=\n  {body}"
            self.covers.append((module,imports-{module},text))
            return name,module
        root,rootmodule=walk(self.cover,[],[])
        for pos in range(0,len(self.covers),PAGE):
            group=self.covers[pos:pos+PAGE]
            mods=set().union(*(r[1] for r in group))
            self.commit(group[0][0],mods,[r[2] for r in group])
        last=f"W90R{self.k}Bound"
        decl=f"radius{self.k}"
        text=(f"theorem {decl} (T : Finset ℕ) (inside : T ⊆ Finset.Icc 1 90) "
              f"(free : (T : Set ℕ).IsAPOfLengthFree 4)\n    (near : (original \\ T).card ≤ {self.k}) : "
              f"(T \\ original).card ≤ {self.bound} :=\n  {root} T inside free near (by simp) (by simp)")
        self.commit(last,[rootmodule],[text])
        return dict(radius=self.k,upper=self.bound,order=self.order,imports=self.modules,
                    used_geometric_clauses=len(ids),total_geometric_clauses=len(self.clauses),
                    cardinal_nodes=len(self.covers),root_module=last,root=NS+"."+decl)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("certificates",type=Path)
    p.add_argument("reference",type=Path)
    p.add_argument("dest",type=Path)
    p.add_argument("radius",type=int)
    a=p.parse_args()
    a.dest.mkdir(parents=True,exist_ok=True)
    reference=json.loads(a.reference.read_bytes())[a.radius]
    export=Export(a.certificates,reference,a.dest)
    result=export.render()
    (a.dest/f"plan-{a.radius}.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k not in ("order","imports")}))
