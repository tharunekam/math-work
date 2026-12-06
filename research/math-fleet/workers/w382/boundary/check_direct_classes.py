"""Generate and kernel-check complete right-half proofs for original first-ten-bit classes."""
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parent / "census"
sys.path.insert(0, str(CENSUS))
from accepted_capacities import restore_capacities
from forward_tables import render_tables
from native_project import configure
from ranged_catalogue import check_prefix


@lru_cache(maxsize=65536)
def capacity(budget, word):
    upper = min(14, word.bit_count())
    if budget == 0:
        return upper
    for step in range(1, 8):
        starts = word & (word >> step) & (word >> (2*step)) & (word >> (3*step))
        if starts:
            a = starts.bit_length() - 1
            return min(upper, max(capacity(budget-1, word ^ (1 << (a+i*step)))
                                  for i in range(4)))
    return upper


def rule_table(width):
    result = []
    for third in range(width):
        row = []
        for step in range(1, min(third//2, width-third-1)+1):
            required = sum(1 << (third-i*step) for i in range(3))
            row.append((required, 1 << (third+step)))
        result.append(row)
    return result


RULES = rule_table(90)
FULL = (1 << 90)-1


def advance(prior, banned, site):
    for required, excluded in RULES[site]:
        if prior & required == required:
            banned |= excluded
    return banned


def plan_suffix(word, population, budget, limit):
    assert word.bit_count() == population
    assert not any(word & (word >> d) & (word >> (2*d)) & (word >> (3*d)) for d in range(1,15))
    banned = 0
    for site in range(45):
        banned = advance(word, banned, site)
    initial = 45, word, banned, 41-population
    masks = set()

    def admissible(mask):
        masks.add(mask)
        return capacity(budget, mask)

    def visit(state):
        site, prior, excluded, need = state
        if not need:
            raise ValueError(f"Counterexample at 41 actual sites: {prior}")
        if site == 90:
            return 1, None
        available = (FULL ^ (excluded & FULL)) >> site
        length = 90-site
        if length <= 23:
            room = admissible(available & ((1 << length)-1))
        else:
            first = length-23
            room = admissible(available & ((1 << first)-1)) + admissible(available >> first)
        if room < need:
            return 1, None
        off = site+1, prior, excluded, need
        size, trace = visit(off)
        children = [(off, trace)]
        if not excluded & (1 << site):
            following = prior | (1 << site)
            on = site+1, following, advance(following, excluded, site), need-1
            count, trace = visit(on)
            children.append((on, trace))
            size += count
        size += 1
        return size, children if size > limit else None

    size, tree = visit(initial)
    return initial, size, tree, masks


def stage(build, prior, executable):
    stock, version, restore = configure(build, prior, executable)
    caps = restore_capacities(build, version)["capacities"]
    dirs = [HERE, CENSUS] + [HERE.parent / name for name in ("lean","halves","forest","unit","extrema","affine","joins")]
    staged = set()
    def copy(module):
        if module in staged or module in stock.BASE or module == "Std":
            return
        staged.add(module)
        destination = build / (module+".lean")
        if not destination.exists():
            candidates = [d / destination.name for d in dirs if (d / destination.name).is_file()]
            if not candidates:
                raise FileNotFoundError(module)
            shutil.copyfile(candidates[0], destination)
        for dep in stock.imports(destination):
            copy(dep)
    copy("SuffixBoundTree")
    restore("SuffixBoundTree")
    return stock, version, caps


def run(build, prior, executable, group):
    stock, version, caps = stage(build, prior, executable)
    plan = json.loads((HERE / "direct/classes.json").read_bytes())
    records = plan["groups"][group]
    population = records[0]["population"]
    namespace = "Erdos142Interval90.SuffixSearch.Group"+str(group)
    def kernel(module, imports, space, lines):
        header = ["import "+name for name in imports]+["", "namespace "+space,
            "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
            "open FourTermInterval.GroupedMask Erdos142Interval90.SuffixSearch",
            "set_option maxRecDepth 131072", "set_option maxHeartbeats 0", ""]
        (build/(module+".lean")).write_text("\n".join(header+lines+["", "end "+space, ""]),
                                           encoding="utf-8", newline="\n")
        stock.kernel(build,module)

    prefix = "DirectG"+str(group)+"X"
    # Distinct namespaces let both sizes export geometric tables named rows.
    front, right = prefix+"Front", prefix+"Right"
    kernel(front, ["SuffixBoundTree","ForwardCap44"], namespace+".Front",
           render_tables(45,caps))
    lines = render_tables(90,list(range(90)))
    cut = next(i for i,x in enumerate(lines) if x.startswith("def fastCap "))
    kernel(right, ["SuffixBoundTree","ForwardCap44"], namespace+".Right", lines[:cut]+[
        "theorem interval (s : Nat → Bool) (free : Free s 23) : count s 0 23 ≤ 14 :=",
        "  bound_sound ForwardCap44.all free 0 23 (by decide)"])
    results = []
    for row in records:
        assert row["population"] == population
        key, words = row["first10"], row["words"]
        assert words == sorted(set(words)) and all(w % 1024 == key for w in words)
        stem = prefix+"Key"+str(key)
        space = namespace+".Key"+str(key)
        # The kernel covers every physical first-half word with this prefix.
        def front_kernel(module, imports, local, equations):
            kernel(module,imports,local,["open "+namespace+".Front"]+equations)
        classified = check_prefix(45,10,key,population,words,caps,384,front,space,stem+"Census",front_kernel)
        cases=[]
        for j,w in enumerate(words):
            cases.append((w,*plan_suffix(w,population,plan["depth"],plan["ground_budget"])))
        masks = sorted(set().union(*(case[-1] for case in cases)))
        leaves = []
        lookup = {}
        for first in range(0,len(masks),32):
            name = stem+"Cells"+str(first//32)
            entries=[]
            for i,m in enumerate(masks[first:first+32],first):
                val = capacity(plan["depth"], m)
                tag=f"cell{i}"
                entries += [f"theorem {tag} : Local 23 {m} {val} :=",
                            f"  cached_value {namespace}.Right.interval {plan['depth']} (by decide +kernel)"]
                lookup[m]=(val,tag)
            kernel(name,[right],space,entries)
            leaves.append(name)
        bank=stem+"Bank"
        entries=[]
        def tree(values):
            if not values:
                return ".empty"
            split=len(values)//2
            k=values[split]
            lower=tree(values[:split])
            upper=tree(values[split+1:])
            val,proof=lookup[k]
            tag=f"node{k}"
            entries.append(f"private def {tag} : BoundTree := .node {lower} {k} {val} {proof} {upper}")
            return tag
        root=tree(masks)
        entries += [f"def bank : BoundTree := {root}", "def weight := score bank.lookup",
                    "theorem sound : AvailabilityCatalogue.ValidScore 90 weight :=",
                    f"  score_valid (bank.oracle {namespace}.Right.interval)"]
        kernel(bank,leaves or [right],space,entries)
        def one(case):
            w, initial, states, tree, _ = case
            name=stem+"W"+str(w)
            local=space+".W"+str(w)
            ground,joins=[],[]
            def prop(state):
                site,prior,banned,need=state
                return (f"AvailabilityCatalogue.classify weight (fun _ => false) {namespace}.Right.rows "
                        f"{90-site} {site} {prior} {banned} {prior-w} {need} = true")
            def make(state,children):
                if children is None:
                    tag=f"ground{len(ground)}"
                    ground.append((tag,prop(state)))
                    return tag
                tags=[make(child,sub) for child,sub in children]
                site,past,banned,need=state
                args=(f"(score := weight) (accept := fun _ => false) (table := {namespace}.Right.rows) "
                      f"(left := {89-site}) (point := {site}) (prior := {past}) (banned := {banned}) "
                      f"(code := {past-w}) (need := {need-1})")
                if len(tags)==1:
                    proof=f"AvailabilityCatalogue.classify_blocked {args} (by decide +kernel) {tags[0]}"
                else:
                    proof=f"AvailabilityCatalogue.classify_split {args} {tags[0]} {tags[1]}"
                tag=f"branch{len(joins)}"
                joins.append(f"private theorem {tag} : {prop(state)} := {proof}")
                return tag
            top=make(initial,tree)
            names=[]
            for first in range(0,len(ground),8):
                part=name+"Ground"+str(first//8)
                kernel(part,[bank],local,[f"theorem {label} : {eq} := by decide +kernel"
                                         for label,eq in ground[first:first+8]])
                names.append(part)
            lines=joins+[f"theorem proved {{s : Nat → Bool}} (free : Free s 90) (left : mask s 0 45 = {w})",
                f"    (size : count s 0 45 = {population}) : count s 0 90 ≤ 40 := by",
                f"  apply right_bound free left size (by decide) sound {namespace}.Right.rows",
                "  unfold rightCheck",
                f"  have ex : PrefixCatalogue.bans {namespace}.Right.rows {w} 45 = {initial[2]} := by decide +kernel",
                "  rw [ex]", f"  exact {top}"]
            kernel(name,names,local,lines)
            return {"word":w,"states":states,"ground":len(ground),"joins":len(joins),"name":name,
                    "theorem":local+".proved"}
        with ThreadPoolExecutor(max_workers=2) as pool:
            proofs=list(pool.map(one,cases))
        done=stem+"Complete"
        lines=[f"theorem original_bound {{s : Nat → Bool}} (free : Free s 90)",
               f"    (first : mask s 0 10 = {key}) (size : count s 0 45 = {population}) : count s 0 90 ≤ 40 := by",
               "  have short : Free s 45 := by","    intro a d pos room p0 p1 p2 p3",
               "    exact free a d pos (by omega) p0 p1 p2 p3",
               "  have h := covered s short first size",
               f"  have entries : words = {words} := by decide +kernel",
               "  rw [entries] at h", "  simp only [List.mem_cons, List.not_mem_nil, or_false] at h"]
        if len(words)==1:
            lines.append(f"  exact {proofs[0]['theorem']} free h size")
        else:
            labels=[f"h{i}" for i in range(len(words))]
            lines+=["  rcases h with "+" | ".join(labels)]
            lines += [f"  · exact {proof['theorem']} free {label} size" for proof,label in zip(proofs,labels)]
        kernel(done,[stem+"Census"]+[r["name"] for r in proofs],space,lines)
        results.append({"key":key,"population":population,"masks":len(masks),"coverage":classified,
                        "cases":proofs,"module":done,"declaration":space+".original_bound"})
    audit=stock.audit(build,prefix+"Audit",[(r["module"],r["declaration"]) for r in results])
    receipt={"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":version,
             "group":group,"results":results,"axioms":audit,"exit_status":0}
    (build/"complete-suffix-classes.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(receipt),flush=True)

if __name__=="__main__":
    run(*(Path(x).resolve() for x in sys.argv[1:4]),int(sys.argv[4]))
