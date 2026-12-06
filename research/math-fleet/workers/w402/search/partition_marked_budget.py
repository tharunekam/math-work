"""Partition exact marked graph certificates at genuine graph-embedding predicates."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def intervals(ids):
    result = []
    for i in sorted(ids):
        if result and result[-1][1] + 1 == i:
            result[-1][1] = i
        else:
            result.append([i, i])
    return result


def children_of(rows):
    edges = []
    for i, row in enumerate(rows):
        children = set()
        for action in row[4]:
            if isinstance(action, dict) and "row" in action:
                child = action["row"]
            elif type(action) is int:
                child = action
            else:
                continue
            if type(child) is not int or not 0 <= child < i:
                raise ValueError("invalid graph successor")
            children.add(child)
        edges.append(sorted(children))
    return edges


def partition(data, limit):
    rows, root = data["rows"], data["root"]
    if root != len(rows) - 1 or data["bound"] != 21 or not (data["exact_two"] and data["near_cubic"]):
        raise ValueError("wrong bounded graph certificate")
    children = children_of(rows)
    diagrams, leaves, splits = {}, [], []

    def reachable(start, blocked):
        todo, seen = [start], set()
        while todo:
            i = todo.pop()
            if i in seen or i in blocked:
                continue
            seen.add(i)
            todo.extend(children[i])
        return seen

    def descend(start, excluded):
        blocked = set(excluded)
        active = reachable(start, blocked)
        ordered = sorted(active)
        if len(active) <= limit:
            occurrence = {i: 0 for i in excluded}
            for i in active:
                for child in children[i]:
                    if child in blocked:
                        occurrence[child] += 1
                    elif child not in active:
                        raise ValueError("a leaf omits a dependency")
            leaf = len(leaves)
            leaves.append({"root":start, "excluded":excluded, "active":len(ordered),
                           "intervals":intervals(ordered), "ids_sha256":digest(
                               "".join(str(i)+"\n" for i in ordered).encode()),
                           "boundary_calls":sorted((i,n) for i,n in occurrence.items() if n)})
            return {"leaf":leaf}
        # In this decreasing DAG, the closest strict dominator has the smallest label.
        # Its rooted dominator subtree counts precisely the states removed by the negative case.
        dominators = {start: 0}
        immediate = {}
        for i in reversed(ordered):
            chain = dominators.pop(i)
            if i != start:
                if not chain:
                    raise ValueError("reachable state lost its dominator chain")
                immediate[i] = (chain & -chain).bit_length() - 1
            through = chain | (1 << i)
            for child in children[i]:
                if child not in blocked:
                    dominators[child] = (dominators[child] & through) if child in dominators else through
        counts = {i: 1 for i in ordered}
        closures = {}
        scores = []
        for i in ordered:
            members = 1 << i
            for child in children[i]:
                if child not in blocked:
                    members |= closures[child]
            closures[i] = members
            if i == start:
                continue
            counts[immediate[i]] += counts[i]
            positive = members.bit_count()
            negative = len(active) - counts[i]
            overlap = positive - counts[i]
            if min(positive, negative) > 0:
                # Prefer balanced real pieces, then fewer repeated graph checks and a smaller diagram.
                scores.append(((max(positive,negative), overlap, rows[i][0], i), i))
        if not scores:
            raise ValueError("no nontrivial geometric cut")
        chosen = min(scores)[1]
        positive = reachable(chosen, blocked)
        negative = reachable(start, blocked | {chosen})
        if len(positive) != closures[chosen].bit_count() or len(negative) != len(active)-counts[chosen]:
            raise ValueError("dominators and independent reachability disagree")
        if positive | negative != active or max(len(positive),len(negative)) >= len(active):
            raise ValueError("the geometric split lost a reachable state or did not shrink")
        diagrams[chosen] = {"id":chosen, "order":rows[chosen][0], "edges":rows[chosen][1]}
        splits.append({"root":start, "excluded":excluded, "diagram":chosen,
                       "before":len(active), "positive":len(positive), "negative":len(negative),
                       "overlap":len(positive & negative)})
        del closures
        return {"diagram":chosen, "present":descend(chosen,excluded),
                "absent":descend(start,excluded+[chosen])}

    tree = descend(root, [])
    union = set()
    for leaf in leaves:
        ids = {i for low, high in leaf["intervals"] for i in range(low, high+1)}
        if ids != reachable(leaf["root"],set(leaf["excluded"])):
            raise ValueError("stored physical intervals differ from the graph closure")
        union.update(ids)
    if len(union) != len(rows):
        raise ValueError("the complete certificate is not covered")
    return {"distance":data["distance"], "rows":len(rows), "root":root, "row_budget":limit,
            "maximum":max(leaf["active"] for leaf in leaves), "checked_occurrences":sum(
                leaf["active"] for leaf in leaves), "tree":tree, "splits":splits,
            "diagrams":list(diagrams.values()), "leaves":leaves}


def main(worker, output, budget):
    if not 100 <= budget <= 6000:
        raise ValueError("unsupported physical row budget")
    pins = json.loads((worker/"checker/first-nontrivial-forks.json").read_bytes())
    output.mkdir(parents=True, exist_ok=True)
    summary = []
    for pin in pins:
        d = pin["distance"]
        path = worker / f"search/certificates/near-distance{d}.json.gz"
        compressed = path.read_bytes()
        blob = hashlib.sha1(b"blob "+str(len(compressed)).encode()+b"\0"+compressed).hexdigest()
        if blob != pin["source_git_blob"]:
            raise ValueError("original upstream graph certificate changed")
        data = json.loads(gzip.decompress(compressed))
        plan = partition(data,budget)
        plan["archive_blob"] = blob
        if plan["rows"] != pin["rows"]:
            raise ValueError("source row total differs")
        raw = (json.dumps(plan, sort_keys=True, separators=(",",":"))+"\n").encode()
        (output/f"distance-{d}.json").write_bytes(raw)
        summary.append({"distance":d,"original":plan["rows"],"occurrences":plan["checked_occurrences"],
                        "maximum":plan["maximum"],"leaves":len(plan["leaves"]),"splits":len(plan["splits"]),
                        "plan_sha256":digest(raw)})
        print("W402_MARKED_PLAN "+raw.decode().strip(), flush=True)
    if sum(row["original"] for row in summary) != 71134:
        raise ValueError("incomplete distance census")
    (output/"summary.json").write_text(json.dumps(summary,indent=2)+"\n",encoding="utf-8")
    print("W402_MARKED_TOTAL "+json.dumps(summary),flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--budget", type=int, default=1800)
    args = parser.parse_args()
    main(args.worker,args.output,args.budget)
