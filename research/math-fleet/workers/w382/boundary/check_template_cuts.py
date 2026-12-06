"""Generate kernel proofs for exact physical left masks from crossing-deletion trees."""
import json


def emit_trees(here, population, projected, masked, root_module, emit):
    directory = here/"matrix/central-compatibility"
    record = json.loads((directory/"template-cuts.json").read_bytes())
    assignment = [tuple(map(int,line.split()))
                  for line in (directory/"maximal-masked-partitions.tsv").read_bytes().splitlines()]
    limit = 40-population
    rows = [(r["early"], 0) for r in projected]
    rows += [(w, shape) for cap,w,shape in assignment if cap == limit]
    fixtures = record["physical_certificates"][str(population)]
    chart = record["lookup"][str(population)]
    assert len(fixtures) == len({r["left"] for r in fixtures}) == 8
    assert len(rows) == chart["entries"]
    module = root_module+"Trees"
    predicates = "Erdos142Interval90.Boundary.CrossingTree."
    proofs = "Erdos142Interval90.Boundary.TemplateCuts."
    projected_proofs = "Erdos142Interval90.Boundary.ProjectedPruning.Data."
    suffix = ((1<<23)-1)<<22
    body, exports = [], []
    internal = leaves = 0
    for i, fixture in enumerate(fixtures):
        w, initial = fixture["left"], fixture["available"]
        nodes, root = fixture["nodes"], fixture["root"]
        assert 0 <= w < 1<<45 and w.bit_count() == population
        assert root == len(nodes)-1 and nodes[root]["available"] == initial
        used = set()
        prefix = f"proof{i:02}Node"
        for j, node in enumerate(nodes):
            available = node["available"]
            assert 0 <= available < 1<<22
            body.append(f"private theorem {prefix}{j} : {predicates}Bounded {w} {suffix|available} {limit} :=")
            if "row" in node:
                leaf = node["row"]
                assert 0 <= leaf < len(rows)
                superset, shape = rows[leaf]
                assert available & superset == available
                if leaf < len(projected):
                    fact = f"{projected_proofs}ProjectedT{limit+1}A{superset}.right_upper"
                else:
                    group = (leaf-len(projected))//96
                    fact = f"({masked}.certified{group:03} ({superset},{shape}) (by decide +kernel))"
                body.append(f"  {proofs}projected_leaf (a := {superset}) {fact} (by decide +kernel)")
                leaves += 1
                continue
            start, step, children = node["start"], node["step"], node["children"]
            points = [start + k*step for k in range(4)]
            assert 0 <= start and step > 0 and points[-1] < 67
            assert len(children) == sum(p >= 45 for p in points) >= 2
            inputs = []
            children = iter(children)
            for p in points:
                if p < 45:
                    assert w >> p & 1
                    inputs.append("(by decide +kernel)")
                else:
                    child = next(children)
                    assert 0 <= child < j and available >> (p-45) & 1
                    assert nodes[child]["available"] == available ^ (1 << (p-45))
                    used.add(child)
                    inputs.append(prefix+str(child))
            body += [f"  {predicates}split (a := {start}) (d := {step}) (by decide) (by decide)",
                     "    "+" ".join(inputs)]
            internal += 1
        assert used == set(range(root))
        declaration = f"treeCase{i:02}"
        body += [f"theorem {declaration} {{s : Nat → Bool}} (free : Free s 90)",
                 f"    (origin : mask s 0 45 = {w}) : count s 0 90 ≤ 40 := by",
                 f"  apply {proofs}exact_case (k := {limit}) free origin",
                 f"  · have aligned : Erdos142Interval90.Boundary.ExactPrefix.availability {w} = {suffix|initial} := by decide +kernel",
                 f"    rw [aligned]", f"    exact {prefix}{root}", "  · decide +kernel"]
        exports.append((module, declaration))
    emit(module, ["TemplateCuts", root_module], body)
    return exports, {"physical_examples":len(fixtures), "internal_nodes":internal, "leaves":leaves}
