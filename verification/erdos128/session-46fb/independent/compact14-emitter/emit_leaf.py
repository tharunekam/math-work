#!/usr/bin/env python3
"""Exact rational D2 q-leaf -> immutable generic Compact14 integer data.

Session sess-20261214-0605-46fb. Original graph/certificate method:
W9061604/W160/W17 and collaborators; generic semantics by session82f0,
dimension14 adaptation by session1a4f, preserved under its original namespace.

This candidate was composed after the local executor went offline. It has not
been executed or Lean-checked. It emits only a conditional leaf theorem.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import lcm
from pathlib import Path
import argparse
import json
import re
import sys

sys.dont_write_bytecode = True
N = 14
SCALE = 40
LABELS = tuple(range(13)) + (14,)
HEAVY = tuple(range(8))
EDGES_ORIGINAL = (
    (0,3),(0,4),(0,5),(0,8),(0,11),(1,4),(1,5),(1,6),(1,8),(1,11),
    (2,5),(2,6),(2,7),(2,8),(2,11),(3,6),(3,7),(3,9),(3,12),
    (4,7),(4,9),(4,12),(5,9),(5,12),(6,10),(7,10),(8,9),(8,14),
    (9,10),(10,11),(10,14),(11,12),(12,14))
EDGES = tuple((LABELS.index(a), LABELS.index(b)) for a,b in EDGES_ORIGINAL)
MAXIMAL = (1038,1052,1336,2360,2416,2528,4544,4615,4739,4801,5127,
           5376,8206,8220,8711,8835,8897,10296,10352,10464,10944)
DOMAIN = {"vertices":list(LABELS),"edges":[list(e) for e in EDGES_ORIGINAL],
          "heavy":list(HEAVY),"alpha":"2/5","orientation":[[0,5]]}
BASELINE_SOURCES = {
    "recursive_complete.py":"54db52632c46cde49c7cc4cd5e729f005141def4f8e9fa8ec4dd9228dcfccd30",
    "recursive_sos.py":"795b74c01cd0bf885df63aed677c666ad28a65641aea389c83b3603a26b24d3d",
    "complete_candidates.py":"c6f49ee0a0f6f31ecacd137bc56384a8d1e5f1e03a157d5febb0a8fb38862189",
    "rlt_search.py":"a959a8f0627ba3bd288ecb40dd63a62677b0940dfe7034a60b01c0576cf5445c",
    "verify.py":"28293ba0138b4609f4ba11358f3fc7457cfc444d990814feb2840e24f4fc3667"}
BASELINE_BINDING = "6858a261082cba00d4f29b0a8c3205a3b5031bdc8e314681623e9c2b625df944"
GENERIC_COMMIT = "054d3f13d80b9859cacafd919109bc2f60791f3b"
ALLOWED_MODULE = re.compile(r"E128Session46fb(?:\.[A-Za-z][A-Za-z0-9_]*)+")


def require(value, message):
    if not value:
        raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


def unique_object(pairs):
    out = {}
    for k,v in pairs:
        require(k not in out, "duplicate JSON key: " + k)
        out[k] = v
    return out


def read_json(raw):
    def bad_constant(value):
        raise ValueError("nonfinite JSON number: " + value)
    return json.loads(raw, object_pairs_hook=unique_object, parse_constant=bad_constant)


def frac(text):
    require(type(text) is str, "rational must be a canonical string")
    q = Q(text)
    require(str(q) == text, "noncanonical rational")
    return q


def vec(a):
    require(type(a) in (list,tuple) and len(a) == N, "wrong vector dimension")
    require(all(type(x) is int for x in a), "vector entries must be integers")
    return tuple(a)


def integer(x, message):
    require(type(x) is int, message)
    return x


def adjacency():
    out = [[0]*N for _ in range(N)]
    for a,b in EDGES:
        out[a][b] = out[b][a] = 1
    return out


def base_rows():
    edge_masks = tuple((1<<a)|(1<<b) for a,b in EDGES)
    independent = lambda m: all(m&e != e for e in edge_masks)
    maximal = tuple(m for m in range(1<<N) if independent(m)
                    and all(m>>i&1 or not independent(m|(1<<i)) for i in range(N)))
    require(maximal == MAXIMAL, "independent-set census differs")
    rows = [(tuple(-((m>>i)&1) for i in range(N)), -Q(2,5)) for m in MAXIMAL]
    rows += [(tuple(int(v in HEAVY) for v in LABELS), Q(1,2))]
    rows += [(tuple(int(v==0)-int(v==5) for v in LABELS), Q(0))]
    return rows


def scale_rows(rows):
    scaled, multipliers = [], []
    for a,b in rows:
        a = vec(a)
        require(type(b) is Q, "row threshold must be an exact Fraction")
        q = (SCALE*b).denominator
        beta = SCALE*q*b
        require(q > 0 and beta.denominator == 1, "row scaling failed")
        A = [q*x for x in a]
        require(all(Q(SCALE*A[i]-int(beta)) == SCALE*q*(Q(a[i])-b) for i in range(N)),
                "scaled row normal changed")
        scaled.append({"row":A, "beta":int(beta), "scale":q})
        multipliers.append(q)
    return scaled, multipliers


def encode_dual(raw, rows, scaled, row_scale, target, threshold):
    require(type(raw) is list, "dual must be a list")
    seen, order, terms, mu = set(), [], [], Q(0)
    original_coeff = [Q(0)]*N
    original_bound = Q(0)
    for item in raw:
        require(type(item) is list and len(item) == 2, "dual term arity")
        i = integer(item[0], "dual index must be integer")
        require(0 <= i <= len(rows) and i not in seen, "invalid or repeated dual index")
        seen.add(i)
        order.append(i)
        value = frac(item[1])
        if i == 0:
            mu = value
            a,b = (1,)*N,Q(1)
        else:
            require(value >= 0, "negative dual row coefficient")
            terms.append((i-1,value/row_scale[i-1]))
            a,b = rows[i-1]
        original_bound += value*b
        for j in range(N):
            original_coeff[j] += value*a[j]
    den = lcm(mu.denominator, *(q.denominator for _,q in terms))
    mass = int(mu*den)
    encoded = [[i,int(q*den)] for i,q in terms]
    require(den > 0 and all(q >= 0 for _,q in encoded), "invalid integer dual")
    coeff = [mass+sum(q*scaled[k]["row"][i] for k,q in encoded) for i in range(N)]
    bound = SCALE*mass+sum(q*scaled[k]["beta"] for k,q in encoded)
    require(all(Q(coeff[i],den) == original_coeff[i] for i in range(N)), "dual coefficient changed")
    require(Q(bound,SCALE*den) == original_bound, "dual bound changed")
    slack = [den*target[i]-coeff[i] for i in range(N)]
    gap = bound-den*threshold
    require(all(x >= 0 for x in slack) and gap >= 0, "dual capacity failed")
    lookup = {i+1:Q(q,den)*row_scale[i] for i,q in encoded}
    lookup[0] = Q(mass,den)
    decoded = [[i,str(lookup[i])] for i in order]
    require(decoded == raw, "capacity dual round-trip changed")
    return {"den":den,"mass":mass,"terms":encoded,"input_order":order,
            "coordinate_slack":slack,"bound_gap":gap}


def encode_leaf(node, rows, adj):
    require(type(node) is list and len(node) == 2 and node[0] in ("q","r"), "closed leaf required")
    raw = node[1]
    require(type(raw) is list and len(raw) == (3 if node[0] == "q" else 2), "leaf payload arity")
    products,halves = raw[:2]
    squares = raw[2] if node[0] == "q" else []
    require(all(type(x) is list for x in (products,halves,squares)), "leaf lists required")
    require(0 < len(halves) <= 4096 and sum(map(len,[products,halves,squares])) <= 16384, "leaf size bound")
    require(0 < len(rows) <= 256, "row count bound")
    require(len(adj) == N and all(len(r) == N for r in adj), "adjacency dimension")
    require(all(type(adj[i][j]) is int and adj[i][j] == adj[j][i]
                for i in range(N) for j in range(N)), "adjacency symmetry")
    require(all(adj[i][i] == 0 for i in range(N)), "adjacency diagonal")
    scaled,row_scale = scale_rows(rows)
    facet_scale = [1]*N+row_scale
    norms = [[SCALE*int(i==j) for j in range(N)] for i in range(N)]
    norms += [[SCALE*x-r["beta"] for x in r["row"]] for r in scaled]
    original_norms = [[Q(int(i==j)) for j in range(N)] for i in range(N)]
    original_norms += [[Q(x)-b for x in a] for a,b in rows]
    adjusted_products = []
    for term in products:
        require(type(term) is list and len(term) == 3, "product arity")
        i,j = integer(term[0],"product index"),integer(term[1],"product index")
        require(0 <= i <= j < len(norms), "product facet index")
        q = frac(term[2])
        require(q >= 0, "negative product coefficient")
        adjusted_products.append((i,j,q/(facet_scale[i]*facet_scale[j])))
    sq_values = []
    for term in squares:
        require(type(term) is list and len(term) == 2, "square arity")
        a,q = vec(term[0]),frac(term[1])
        require(q >= 0, "negative square coefficient")
        sq_values.append((a,q))
    half_values = []
    for term in halves:
        require(type(term) is list and len(term) == 5, "half arity")
        mask,pivot = integer(term[0],"half mask"),integer(term[1],"half pivot")
        require(0 <= mask < 1<<N and 0 <= pivot < N and not (mask>>pivot&1), "half pivot/mask")
        q = frac(term[2])
        require(q > 0, "nonpositive half coefficient")
        half_values.append((mask,pivot,q,term[3],term[4]))
    require(sum((q for _,_,q,_,_ in half_values),Q(0)) == 1, "half weights do not sum to one")
    weights = [q for _,_,q in adjusted_products]+[q for _,q in sq_values]+[q for _,_,q,_,_ in half_values]
    den = lcm(*(q.denominator for q in weights))
    P = [[i,j,int(q*den)] for i,j,q in adjusted_products]
    S = [[list(a),int(q*den)] for a,q in sq_values]
    H = []
    for mask,pivot,q,lo,hi in half_values:
        I = [(mask>>i)&1 for i in range(N)]
        low = encode_dual(lo,rows,scaled,row_scale,[-x for x in I],-20)
        high = encode_dual(hi,rows,scaled,row_scale,[I[i]+int(i==pivot) for i in range(N)],20)
        H.append({"mask":mask,"pivot":pivot,"weight":int(q*den),"low":low,"high":high})
    require(sum(h["weight"] for h in H) == den, "integer half sum changed")
    residual = [[3200*den for _ in range(N)] for _ in range(N)]
    rational = [[Q(1,25) for _ in range(N)] for _ in range(N)]
    def subtract_integer(weight,a,b,scale):
        for i in range(N):
            for j in range(N):
                residual[i][j] -= scale*weight*(a[i]*b[j]+a[j]*b[i])
    def subtract_rational(weight,a,b):
        for i in range(N):
            for j in range(N):
                rational[i][j] -= weight*(a[i]*b[j]+a[j]*b[i])/2
    for original,(i,j,weight) in zip(products,P):
        subtract_integer(weight,norms[i],norms[j],25)
        subtract_rational(frac(original[2]),original_norms[i],original_norms[j])
        require(Q(weight,den)*facet_scale[i]*facet_scale[j] == frac(original[2]), "product round-trip")
    for original,(a,weight) in zip(squares,S):
        subtract_integer(weight,a,a,40000)
        subtract_rational(frac(original[1]),list(map(Q,a)),list(map(Q,a)))
        require(Q(weight,den) == frac(original[1]), "square round-trip")
    for original,h in zip(halves,H):
        mask,pivot = h["mask"],h["pivot"]
        I = [(mask>>i)&1 for i in range(N)]
        neighbor = [I[i]*adj[pivot][i] for i in range(N)]
        forms = [[Q(int(i==j)*I[i]) for j in range(N)] for i in range(N)]
        forms[pivot] = [Q(1,2)-x for x in I]
        require(all(sum(forms[i][j] for i in range(N)) == Q(1,2) for j in range(N)), "half mass identity")
        for i in range(N):
            for j in range(N):
                energy2 = 2*adj[i][j]*I[i]*I[j]-2*I[i]*neighbor[j]-2*neighbor[i]*I[j]+neighbor[i]+neighbor[j]
                residual[i][j] -= 40000*h["weight"]*energy2
        for i in range(N):
            for j in range(i+1,N):
                if adj[i][j]:
                    subtract_rational(2*frac(original[2])*adj[i][j],forms[i],forms[j])
        require(Q(h["weight"],den) == frac(original[2]), "half weight round-trip")
    require(all(residual[i][j] == residual[j][i] >= 0 for i in range(N) for j in range(N)), "negative/asymmetric residual")
    require(all(Q(residual[i][j],80000*den) == rational[i][j] for i in range(N) for j in range(N)), "integer/rational matrix identity")
    return {"dimension":N,"scale":SCALE,"rows":scaled,"original_rows":[[list(a),str(b)] for a,b in rows],
            "adjacency":adj,"den":den,"products":P,"squares":S,"halves":H,
            "integer_residual":residual,"matrix_entries_checked":N*N,
            "all_original_coefficients_roundtrip_exact":True,
            "all_capacity_duals_roundtrip_exact":True,
            "integer_matrix_equals_scaled_rational_matrix":True,
            "max_row_scale":max(row_scale),"den_digits":len(str(den))}


def tab(values):
    return "tab ["+", ".join(map(str,values))+"]"


def z(value):
    return str(value) if value >= 0 else "("+str(value)+")"


def table(matrix):
    return tab(tab(z(x) for x in row) for row in matrix)


def emit_lean(data,module):
    r = len(data["rows"])
    lines = ["import E128Session1a4f.Compact.Certificate","",
             "/- Exact conditional D2 q-leaf candidate. No full donor theorem is asserted.",
             "Original certificate method: W9061604/W160/W17 and collaborators.",
             "Generic semantics: session82f0; exact dimension14 sources: session1a4f.",
             "Emitter: sess-20261214-0605-46fb. Source/receipt hashes accompany this file. -/",
             "set_option autoImplicit false","",f"namespace {module}","",
             "open E128Session1a4f.Compact","universe u",
             "def tab {α : Type u} (xs : List α) : Fin xs.length → α := fun i => xs.get i","",
             "def adj : IMat := "+table(data["adjacency"]),"",
             "def graph : Graph :=",
             "  { adj := adj","    symm := by decide +kernel","    diag := by decide +kernel }","",
             f"def system : LinearSystem {r} :=",
             "  { row := "+table(x["row"] for x in data["rows"]),
             "    beta := "+tab(z(x["beta"]) for x in data["rows"])+" }",""]
    for k,h in enumerate(data["halves"]):
        for part in ("low","high"):
            d = h[part]
            lines += [f"def {part}{k} : Dual {r} :=",f"  {{ den := {d['den']}",
                      f"    massCoeff := {z(d['mass'])}",f"    terms := {len(d['terms'])}",
                      "    row := "+tab(i for i,q in d["terms"]),
                      "    coeff := "+tab(q for i,q in d["terms"])+" }",""]
    lines += [f"def certificate : Leaf {r} :=",f"  {{ den := {data['den']}",
              f"    productCount := {len(data['products'])}",
              "    products := "+tab(f"⟨{i}, {j}, {q}⟩" for i,j,q in data["products"]),
              f"    squareCount := {len(data['squares'])}",
              "    squares := "+tab("⟨"+tab(z(x) for x in a)+f", {q}⟩" for a,q in data["squares"]),
              f"    halfCount := {len(data['halves'])}",
              "    halves := "+tab(f"⟨⟨{h['mask']}, {h['pivot']}⟩, {h['weight']}, low{k}, high{k}⟩"
                                  for k,h in enumerate(data["halves"]))+" }","",
              "set_option maxHeartbeats 8000000 in","set_option maxRecDepth 100000 in",
              "theorem checked : CheckLeaf system graph certificate := by","  decide +kernel","",
              "theorem conditional (w : W) (hw : ∀ i, 0 ≤ w i) (hs : system.Holds w) :",
              "    Good graph w :=",
              "  leaf_sound system graph certificate checked w hw hs","",
              f"end {module}",""]
    return "\n".join(lines)


def emit_contract(data,module):
    r = len(data["rows"])
    lines = [f"import {module}","","set_option autoImplicit false",
             "namespace E128Expected46fb","open scoped BigOperators","universe u",
             "def tab {α : Type u} (xs : List α) : Fin xs.length → α := fun i => xs.get i","",
             "def expectedAdj : Fin 14 → Fin 14 → ℤ := "+table(data["adjacency"]),
             f"def expectedRows : Fin {r} → Fin 14 → ℤ := "+table(x["row"] for x in data["rows"]),
             f"def expectedBeta : Fin {r} → ℤ := "+tab(z(x["beta"]) for x in data["rows"]),"",
             "/-- Every closed integer row, including the signed branch path, remains a premise.",
             "The conclusion is expanded in ordinary real sums, independently of Good/Holds. -/",
             "theorem conditional_leaf_type (w : Fin 14 → ℝ) (hw : ∀ i, 0 ≤ w i)",
             f"    (hs : ∀ r : Fin {r}, 0 ≤ ∑ i : Fin 14,",
             "      (((40 * expectedRows r i - expectedBeta r : ℤ) : ℝ) * w i)) :",
             "    ∃ t : Fin 14 → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧",
             "      (∑ i, t i) = (∑ i, w i) / 2 ∧",
             "      (∑ i, ∑ j, (expectedAdj i j : ℝ) * t i * t j) ≤",
             "        (∑ i, w i)^2 / 25 := by",
             f"  exact {module}.conditional w hw hs","",
             "end E128Expected46fb",""]
    return "\n".join(lines)


def selfcheck():
    rows = [((3,)+(0,)*(N-1),Q(5,3))]
    sq = [0]*N
    sq[1],sq[2] = 1,-1
    products = [[N,N,"1/1000"]]
    halves = [[0,0,"1",[[0,"0"]],[[1,"1/3"]]]]
    squares = [[sq,"1/10000"]]
    node = ["q",[products,halves,squares]]
    data = encode_leaf(node,rows,[[0]*N for _ in range(N)])
    require(data["rows"][0]["scale"] == 3 and data["rows"][0]["beta"] == 200, "non-grid row")
    require(data["halves"][0]["high"]["den"] == 9, "dual scaling")
    require(data["halves"][0]["high"]["terms"] == [[0,1]], "dual coefficient scaling")
    require(data["products"] == [[N,N,10]] and data["den"] == 90000, "product scaling")
    require(data["matrix_entries_checked"] == 196, "matrix coverage")
    print(json.dumps({"status":"synthetic_non_grid_arithmetic_passed",
                      "Lean_acceptance":False,"D2_proved":False},sort_keys=True))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--input",type=Path)
    cli.add_argument("--input-sha256")
    cli.add_argument("--module",default="E128Session46fb.Compact14Probe14")
    cli.add_argument("--output",type=Path)
    cli.add_argument("--self-check",action="store_true")
    args = cli.parse_args()
    if args.self_check:
        selfcheck()
        return
    require(args.input is not None and args.output is not None, "--input and --output required")
    require(type(args.input_sha256) is str and re.fullmatch(r"[0-9a-f]{64}",args.input_sha256), "input hash required")
    require(ALLOWED_MODULE.fullmatch(args.module) is not None, "owned module namespace required")
    require(not args.output.exists(), "refuse to overwrite an output directory")
    raw = args.input.read_bytes()
    require(len(raw) <= 4*1024*1024 and sha256(raw).hexdigest() == args.input_sha256, "input bytes/hash differ")
    record = read_json(raw)
    require(record.get("domain") == DOMAIN and record.get("alpha") == "2/5", "exact oriented D2 domain required")
    require(record.get("sources") == BASELINE_SOURCES, "baseline source binding mismatch")
    require(sha256(canonical({"domain":DOMAIN,"sources":BASELINE_SOURCES}).encode()).hexdigest() == BASELINE_BINDING, "internal binding mismatch")
    require(record.get("binding") == BASELINE_BINDING, "record binding mismatch")
    path = record.get("path")
    require(type(path) is list and len(path) <= 233, "bounded signed path required")
    rows = base_rows()
    for item in path:
        require(type(item) is list and len(item) == 2, "signed path row arity")
        a,b = vec(item[0]),frac(item[1])
        require(any(a), "zero branch normal")
        rows.append((a,b))
    require(type(record.get("depth")) is int and record["depth"] == len(path), "record depth mismatch")
    require(type(record.get("node")) is int and record["node"] > 0, "record node id")
    require(record.get("tree",[None])[0] == "q", "one closed q leaf required")
    data = encode_leaf(record["tree"],rows,adjacency())
    lean = emit_lean(data,args.module)
    contract = emit_contract(data,args.module)
    require(len(lean.encode()) <= 524288 and len(contract.encode()) <= 524288, "source byte budget")
    out = args.output.resolve()
    out.mkdir(parents=True)
    (out/"input-record.json").write_bytes(raw)
    (out/"integer-data.json").write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
    (out/"Candidate.lean").write_text(lean)
    (out/"Expected.lean").write_text(contract)
    receipt = {
        "schema_version":1,"session_id":"sess-20261214-0605-46fb",
        "status":"EXACT_INTEGER_CONDITIONAL_SOURCE_EMITTED_NOT_LEAN_CHECKED",
        "scope":"conditional_leaf_only","input_sha256":args.input_sha256,
        "input_source_path":str(args.input),"source_domain_binding":BASELINE_BINDING,
        "declared_search_source_hashes":BASELINE_SOURCES,
        "search_source_file_bytes_verified_in_this_process":False,
        "generator_sha256":sha256(Path(__file__).read_bytes()).hexdigest(),
        "generic_dependency_commit":GENERIC_COMMIT,"domain":DOMAIN,
        "signed_path":path,"signed_path_sha256":sha256(canonical(path).encode()).hexdigest(),
        "module":args.module,"target_path":"lemmas/"+args.module.replace(".","/")+".lean",
        "contract_target":"verification/erdos128/session-46fb/harness/contracts/compact14-qleaf.lean",
        "theorems":[args.module+".checked",args.module+".conditional"],
        "contract_theorems":["E128Expected46fb.conditional_leaf_type"],
        "lean_sha256":sha256(lean.encode()).hexdigest(),"lean_bytes":len(lean.encode()),
        "contract_sha256":sha256(contract.encode()).hexdigest(),
        "integer_data_sha256":sha256((out/"integer-data.json").read_bytes()).hexdigest(),
        "rows":len(rows),"base_rows":23,"path_rows":len(path),
        "products":len(data["products"]),"halves":len(data["halves"]),
        "squares":len(data["squares"]),"den_digits":data["den_digits"],
        "max_row_scale":data["max_row_scale"],"matrix_entries_checked":196,
        "integer_fraction_identity_checked":True,"capacity_roundtrips_checked":True,
        "full_D2_donor_proved":False,"Lean_acceptance":False,"registered_stock_verdict":None}
    (out/"generation-receipt.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
    print(json.dumps(receipt,sort_keys=True))


if __name__ == "__main__":
    main()
