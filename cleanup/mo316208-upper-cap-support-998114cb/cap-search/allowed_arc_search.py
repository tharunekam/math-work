"""Compact directed-arc candidate search across the archived compatible upper maps."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from math import lcm
from pathlib import Path
import sys
from time import monotonic

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_array

from arc_search import ROOT, encoded, fronts, moduli, motif_edges, partial_fractions, propagate

SOURCES = (("s",2), ("s",4), ("s",10), ("s",11), ("s",12), ("s",13))
EXITS = (("e",0), ("e",1), ("e",4), ("e",10), ("e",11), ("e",12))
PORTS = len(SOURCES)
ARCHIVE_DIR = ROOT / "allowed-upper"
MAP_FILE = ARCHIVE_DIR / "allowed_maps.json"
MAP_SET_SHA256 = "480344a6b9bdcaa582030e4114030cb9eb4a08c179daa96020894a20178bbcb2"
CHOICES_SHA256 = "8c035e7069149e7a7adaed13c6b3b8afb2c842dcac42b9286dbaef853c9d8cdb"
sys.path.insert(0, str(ARCHIVE_DIR))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def validated_maps(maps):
    result = [tuple(u) for u in maps]
    require(len(result)==30 and len(set(result))==30, "expected 30 distinct archived maps")
    for u in result:
        require(len(u)==PORTS and all(type(i) is int for i in u) and
                sorted(u)==list(range(PORTS)), "invalid upper port permutation")
    canonical = json.dumps(sorted(result),separators=(",",":")).encode()
    require(sha256(canonical).hexdigest()==MAP_SET_SHA256, "unexpected archived map set")
    return result


def chains(graph, extra_nodes):
    nodes = set(graph) | set(graph.values()) | extra_nodes | set(SOURCES) | set(EXITS)
    targets = set(graph.values())
    require(len(targets)==len(graph), "fixed edges have duplicate incoming slots")
    component, heads, tails = {}, [], []
    for start in sorted(nodes-targets, key=repr):
        i = len(heads)
        heads.append(start)
        p = start
        while True:
            require(p not in component, "fixed paths overlap")
            component[p] = i
            if p not in graph:
                tails.append(p)
                break
            p = graph[p]
    require(len(component)==len(nodes), "fixed edges contain a directed cycle")
    return component, heads, tails


def chain_domains(graph, outs, ins, maps):
    c, heads, tails = chains(graph, outs|ins)
    source_at = {c[node]:i for i,node in enumerate(SOURCES)}
    exit_at = {c[node]:j for j,node in enumerate(EXITS)}
    require(all(heads[i]==SOURCES[k] for i,k in source_at.items()), "fixed source has predecessor")
    require(all(tails[i]==EXITS[k] for i,k in exit_at.items()), "fixed exit has successor")
    require(all(tails[c[a]]==a for a in outs) and all(heads[c[b]]==b for b in ins),
            "residual slot overlaps a fixed edge")
    pairs = [(source_at[i],exit_at[i]) for i in source_at.keys() & exit_at.keys()]
    eligible = [i for i,u in enumerate(maps) if all(u[k]==j for k,j in pairs)]
    require(bool(eligible), "no archived map supports all fixed terminal paths together")
    allowed_pairs = {(k,maps[i][k]) for i in eligible for k in range(PORTS)}
    arcs = []
    for a in sorted(outs):
        ca = c[a]
        for b in sorted(ins):
            cb = c[b]
            if a==b or ca==cb:
                continue
            if ca in source_at and cb in exit_at and (source_at[ca],exit_at[cb]) not in allowed_pairs:
                continue
            arcs.append((a,b))
    return c, len(heads), source_at, eligible, arcs


class IntegerModel:
    def __init__(self):
        self.lower, self.upper, self.integral = [], [], []
        self.row_index, self.col_index, self.coeff = [], [], []
        self.row_lower, self.row_upper = [], []

    def variable(self, lower, upper, integer=False):
        i = len(self.lower)
        self.lower.append(lower)
        self.upper.append(upper)
        self.integral.append(int(integer))
        return i

    def row(self, terms, lower, upper):
        r = len(self.row_lower)
        for i,v in terms.items():
            if v:
                self.row_index.append(r)
                self.col_index.append(i)
                self.coeff.append(v)
        self.row_lower.append(lower)
        self.row_upper.append(upper)

    def scipy_problem(self):
        mat = coo_array((np.array(self.coeff,dtype=float),
                         (np.asarray(self.row_index,dtype=np.int32),
                          np.asarray(self.col_index,dtype=np.int32))),
                        shape=(len(self.row_lower),len(self.lower))).tocsc()
        mat.indices = mat.indices.astype(np.int32)
        mat.indptr = mat.indptr.astype(np.int32)
        return dict(c=np.zeros(len(self.lower)), integrality=np.asarray(self.integral,dtype=np.int32),
                    bounds=Bounds(self.lower,self.upper),
                    constraints=LinearConstraint(mat,self.row_lower,self.row_upper))


def build(C, shift, sink, maps, core_id=None):
    maps = validated_maps(maps)
    require(type(C) is int and C>=26, "width is outside the archived replay domain")
    require(shift%2==sink%2==C%2, "translation and sink must have the width parity")
    slots, front = fronts(C)
    motif = motif_edges(shift,core_id)
    require(all(a%2==b%2 for a,b in motif if isinstance(a,int) and isinstance(b,int)),
            "the four-bridge parity proof requires same-parity fixed HH corrections")
    require(not partial_fractions(encoded(motif)), "nonneutral motif")
    fixed_out = {a for a,b in motif if isinstance(a,int)}
    fixed_in = {b for a,b in motif if isinstance(b,int)}
    require(fixed_out<=slots[0] and fixed_in<=slots[1], "motif uses an occupied high slot")
    require(sink in slots[0]-fixed_out, "sink has no free outgoing slot")
    graph = front | dict(motif) | {sink:EXITS[0]}
    require(len(graph)==len(front)+len(motif)+1, "duplicate fixed outgoing slot")
    outs, ins = slots[0]-fixed_out-{sink}, slots[1]-fixed_in
    require(len(outs)==len(ins), "incompatible directed slot counts")
    comp, nc, source_colors, eligible, initial = chain_domains(graph,outs,ins,maps)
    arcs, rounds = propagate(initial)

    model = IntegerModel()
    av = {e:model.variable(0,1,True) for e in arcs}
    selectors = [model.variable(0,int(i in eligible),True) for i in range(len(maps))]
    model.row({v:1 for v in selectors},1,1)
    cv = [model.variable(source_colors.get(i,0),source_colors.get(i,PORTS-1)) for i in range(nc)]
    rank = [model.variable(0,nc-1) for i in range(nc)]
    # An exit inherits the index of its selected source. A single selector
    # vector is shared by all six exit constraints.
    for j,node in enumerate(EXITS):
        terms = {v:-u.index(j) for v,u in zip(selectors,maps)}
        terms[cv[comp[node]]] = 1
        model.row(terms,0,0)
    out_edges, in_edges, poles = defaultdict(dict), defaultdict(dict), defaultdict(list)
    for (a,b),v in av.items():
        i,j = comp[a],comp[b]
        out_edges[a][v] = in_edges[b][v] = 1
        poles[a+b].append((a,b))
        model.row({cv[i]:1,cv[j]:-1,v:PORTS-1},-np.inf,PORTS-1)
        model.row({cv[i]:-1,cv[j]:1,v:PORTS-1},-np.inf,PORTS-1)
        model.row({rank[i]:1,rank[j]:-1,v:nc},-np.inf,nc-1)
        if a<b and (b,a) in av:
            model.row({v:1,av[(b,a)]:1},0,1)
    for a in sorted(outs): model.row(out_edges[a],1,1)
    for b in sorted(ins): model.row(in_edges[b],1,1)
    nmod = 0
    for es in poles.values():
        common = lcm(*(abs(b-a) for a,b in es))
        weights = {av[(a,b)]:common//(b-a) for a,b in es}
        for md in moduli(weights.values(),common):
            co = {i:(w+md//2)%md-md//2 for i,w in weights.items() if w%md}
            if not co: continue
            lower = -((-sum(v for v in co.values() if v<0))//md)
            upper = sum(v for v in co.values() if v>0)//md
            co[model.variable(lower,upper,True)] = -md
            model.row(co,0,0)
            nmod += 1
    info = dict(C=C,shift=shift,sink=sink,core_id=core_id,initial_arcs=len(initial),
                arcs=len(arcs),free_slots=len(outs),propagation_rounds=rounds,chain_components=nc,
                map_count=len(maps),eligible_maps=eligible,modular_equations=nmod,
                variables=len(model.lower),constraints=len(model.row_lower))
    return model.scipy_problem(), arcs, selectors, info


def write_json(path, data):
    # An individual output becomes visible only after its complete write.
    tmp = path.with_suffix(path.suffix+".tmp")
    tmp.write_text(json.dumps(data,sort_keys=True,indent=2)+"\n")
    tmp.replace(path)


def binary_selection(vals, description):
    require(np.isfinite(vals).all() and np.all(np.abs(vals-np.round(vals))<1e-5) and
            np.all((vals>=-1e-5)&(vals<=1+1e-5)), "invalid "+description+" values")
    return np.flatnonzero(vals>.5).tolist()


def verify_incumbent(vals, arcs, selectors, maps, info, output, replay_allowed):
    active = binary_selection(vals[:len(arcs)],"arc")
    selected = binary_selection(vals[selectors],"selector")
    require(len(selected)==1 and selected[0] in info["eligible_maps"],"no unique eligible map")
    i = selected[0]
    C, shift, sink, core = (info[k] for k in ("C","shift","sink","core_id"))
    edges = encoded(motif_edges(shift,core))+[arcs[j] for j in active]
    candidate = dict(C=C,shift=shift,sink=sink,core_id=core,U=list(maps[i]),
                     selected_map_index=i,edges=edges)
    cpath = output.with_suffix(".candidate.json")
    write_json(cpath,candidate)
    info.update(candidate_sha256=digest(cpath),selected_map_index=i,selected_U=list(maps[i]))
    result = replay_allowed(C,sink,edges)
    require(tuple(result["U"])==tuple(maps[i]),"physical upper routing differs from selected map")
    perms = result["permutations"]
    require(len(perms)==48 and {(r["t"],r["m"]) for r in perms}==
            {(t,m) for t in range(22,30) for m in range(2,8)}, "incomplete replay")
    for r in perms:
        n = r["n"]
        require(n==C+r["t"]+8*r["m"] and len(r["permutation"])==n and
                set(r["permutation"])==set(range(1,n+1)), "invalid concrete permutation")
    rpath = output.with_suffix(".replay.json")
    write_json(rpath,result)
    info.update(exact_replay_passed=True,finite_paths=len(perms),replay_sha256=digest(rpath))


def run(C, shift, sink, seconds, output, core_id=None, build_only=False):
    start = monotonic()
    output = Path(output)
    output.parent.mkdir(parents=True,exist_ok=True)
    info = dict(C=C,shift=shift,sink=sink,core_id=core_id,build_only=build_only,
                seconds_requested=seconds,candidate_found=False,exact_replay_passed=False,
                formal_exclusion=False,full_problem_solved=False)
    stage = "build"
    try:
        require(seconds>0,"positive time limit required")
        maps = validated_maps(json.loads(MAP_FILE.read_bytes()))
        info["source_sha256"] = digest(__file__)
        info["dependencies_sha256"] = {name:digest(path) for name,path in (
            ("arc_search",ROOT/"cap-search/arc_search.py"),("port_filter",ROOT/"triage-upper/port_filter.py"),
            ("fixed_cap_replay",ROOT/"cap_replay_review.py"),("allowed_maps",MAP_FILE))}
        if core_id is not None:
            info["dependencies_sha256"]["corrections"] = digest(ROOT/"triage-upper/eight-corrections.json")
        problem, arcs, selectors, desc = build(C,shift,sink,maps,core_id)
        info.update(desc,build_seconds=monotonic()-start,allowed_map_set_sha256=MAP_SET_SHA256,
                    matrix_nonzeros=problem["constraints"].A.nnz)
        if not build_only:
            from replay_allowed import replay_allowed
            info["dependencies_sha256"]["allowed_replay"] = digest(ARCHIVE_DIR/"replay_allowed.py")
            witness_digest = digest(ARCHIVE_DIR/"witness_choices.json")
            require(witness_digest==CHOICES_SHA256,"unexpected archived lower witness choices")
            info["dependencies_sha256"]["witness_choices"] = witness_digest
        write_json(output.with_suffix(".model.json"),info)
        if build_only:
            info["status"] = "built"
        else:
            stage = "solver"
            result = milp(**problem,options={"time_limit":seconds,"presolve":True,"mip_rel_gap":0})
            info.update(status=int(result.status),message=str(result.message),candidate_found=result.x is not None)
            if result.x is not None:
                stage = "replay"
                verify_incumbent(result.x,arcs,selectors,maps,info,output,replay_allowed)
    except Exception as error:
        info.update(failure_stage=stage,error=type(error).__name__+": "+str(error))
    info["total_seconds"] = monotonic()-start
    write_json(output.with_suffix(".receipt.json"),info)
    print(json.dumps(info,sort_keys=True),flush=True)
    return info


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("C",type=int)
    parser.add_argument("shift",type=int)
    parser.add_argument("sink",type=int)
    parser.add_argument("--core-id",type=int,choices=range(6))
    parser.add_argument("--seconds",type=float,default=60)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--build-only",action="store_true")
    result = run(**vars(parser.parse_args()))
    sys.exit(1 if "failure_stage" in result else 0)
