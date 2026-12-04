"""Match translated C181 high ports with exact rational midpoint conservation."""
import argparse
from collections import defaultdict
import json
from math import lcm
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'solver-deps'))
from ortools.sat.python import cp_model
from translated_sat import cycle_sets
from wide_extension import input_data, midpoint_candidates
from three_bridge import pole_table


def prime_powers(value):
    result = []
    prime = 2
    while prime * prime <= value:
        power = 1
        while value % prime == 0:
            power *= prime
            value //= prime
        if power > 1:
            result.append(power)
        prime += 1
    if value > 1:
        result.append(value)
    return result


BRIDGES = {
    'f4': [(4,-2),(7,5),(1,3)],
    'f82': [(82,-52),(160,108),(4,56)],
    'f82r87f9': [(82,-52),(160,108),(4,56),(-46,87),(110,156),(64,18),(9,-2),(12,10),(6,8)],
    'f82r87f8': [(82,-52),(160,108),(4,56),(-46,87),(110,156),(64,18),(8,-2),(11,9),(5,7)],
}


def prepare(variant='f4'):
    width, seed, bulk, outs, ins = input_data(104)
    bridge = BRIDGES[variant]
    fixed = seed + bridge
    parents = {}
    def root(vertex):
        if vertex not in parents:
            parents[vertex] = vertex
        if parents[vertex] != vertex:
            parents[vertex] = root(parents[vertex])
        return parents[vertex]
    for left, right in bulk + fixed:
        a, b = root(left), root(right)
        assert a != b
        parents[a] = b
    outs = sorted(set(outs) - {a for a, b in bridge})
    ins = sorted(set(ins) - {b for a, b in bridge})
    components = {r: i + 1 for i, r in enumerate(sorted({root(v) for v in outs + ins}))}
    out_component = {v: components[root(v)] for v in outs}
    in_component = {v: components[root(v)] for v in ins}
    return width, fixed, bulk, out_component, in_component


def restrict_group(arcs):
    """Each jump length may take one of its available signs or may be omitted."""
    arcs = set(arcs)
    while arcs:
        lengths = sorted({abs(b-a) for a,b in arcs})
        scale = lcm(*lengths)
        choices = defaultdict(list)
        for a,b in arcs:
            choices[abs(b-a)].append(((a,b), scale//(b-a)))
        removed = set()
        for modulus in prime_powers(scale):
            active = [[(e,w%modulus) for e,w in options] for options in choices.values() if options[0][1]%modulus]
            prefix = [{0}]
            for options in active:
                prefix.append({(s+v)%modulus for s in prefix[-1] for v in [0, *(w for _,w in options)]})
            suffix = {0}
            for idx in reversed(range(len(active))):
                options = active[idx]
                for edge,w in options:
                    if all((-w-s)%modulus not in suffix for s in prefix[idx]):
                        removed.add(edge)
                suffix = {(s+v)%modulus for s in suffix for v in [0, *(w for _,w in options)]}
        if not removed:
            return {edge: scale//(edge[1]-edge[0]) for edge in sorted(arcs)}, scale
        arcs -= removed
    return {}, 1


def add_neutrality(model, terms, scale):
    # |sum(w*x)| < 257*scale since there are fewer than 257 signed arcs at a midpoint.
    assert len(terms) < 257 and scale%257
    if sum(abs(w) for flag,w in terms) < 1<<39:
        model.add(sum(flag*w for flag,w in terms) == 0)
        return
    for modulus in [*prime_powers(scale), 257]:
        normalized = [(flag,(w+modulus//2)%modulus-modulus//2) for flag,w in terms]
        normalized = [(flag,w) for flag,w in normalized if w]
        if not normalized:
            continue
        lo = -(-sum(min(w,0) for _,w in normalized)//modulus)
        hi = sum(max(w,0) for _,w in normalized)//modulus
        quotient = model.new_int_var(lo,hi,'')
        model.add(sum(flag*w for flag,w in normalized) == modulus*quotient)


def run(args):
    width,fixed,bulk,outs,ins = prepare(args.variant)
    additional = []
    if args.packets or args.fixed_hh:
        assert args.variant=='f4'
        from packet_screen import residual,freeze
        if args.fixed_hh:
            additional,outs,ins = freeze([tuple(e) for e in json.loads(args.fixed_hh.read_text())['hh_edges']])
        else:
            additional,outs,ins = residual(args.packets)
        fixed += additional
        labels = {c:i+1 for i,c in enumerate(sorted(set(outs.values()) | set(ins.values())))}
        outs = {a:labels[c] for a,c in outs.items()}
        ins = {b:labels[c] for b,c in ins.items()}
    groups,_ = midpoint_candidates(outs, ins)
    model = cp_model.CpModel()
    by_out,by_in = defaultdict(list),defaultdict(list)
    arcs = {}
    for midpoint,raw in sorted(groups.items()):
        local = [e for e in raw if outs[e[0]] != ins[e[1]]]
        weights,scale = restrict_group(local)
        if not weights:
            continue
        terms = []
        for (a,b),weight in weights.items():
            flag = model.new_bool_var(f'e{a}_{b}')
            arcs[a,b] = flag
            by_out[a].append(flag)
            by_in[b].append(flag)
            terms.append((flag,weight))
            if (b,a) in arcs:
                model.add_at_most_one(flag,arcs[b,a])
        add_neutrality(model,terms,scale)
        if args.channel_primes:
            from prime_channel import strengthen
            strengthen(model,weights,scale,arcs)
    sources = {b:model.new_bool_var(f's{b}') for b in ins}
    sinks = {a:model.new_bool_var(f'z{a}') for a in outs}
    if args.maximize:
        target = len(outs)-1
        n_edges = model.new_int_var(args.min_hh,target,'selected_hh_count')
        model.add(n_edges == sum(arcs.values()))
        full = model.new_bool_var('full')
        model.add(n_edges == target).only_enforce_if(full)
        model.add(n_edges < target).only_enforce_if(full.Not())
        model.maximize(n_edges)
    else:
        model.add_exactly_one(sources.values())
        model.add_exactly_one(sinks.values())
    for b in ins:
        model.add_exactly_one([*by_in[b],sources[b]])
    for a in outs:
        model.add_exactly_one([*by_out[a],sinks[a]])
    for v in ins.keys() & outs.keys():
        different = model.add(sources[v] + sinks[v] <= 1)
        if args.maximize:
            different.only_enforce_if(full)
    # At an odd midpoint sum, every jump has odd denominator and a zero sum
    # requires an even number of arcs modulo 2. Every even-midpoint arc preserves
    # parity. Therefore selected outgoing and incoming labels have equal parity
    # sums. The original slot sums agree modulo 2, and every fixed P packet is neutral.
    odd_difference = sum(f for v,f in sources.items() if v%2) - sum(f for v,f in sinks.items() if v%2)
    # At an odd midpoint the inverse odd jump has opposite residues mod four
    # for each outgoing parity. Even midpoints preserve the outgoing parity.
    free_imbalance = sum(a%2 for a in outs) - sum(b%2 for b in ins)
    model.add(free_imbalance + odd_difference == 4 * model.new_int_var(-len(ins),len(outs),''))
    if args.source is not None:
        model.add(sources[args.source]==1)
    if args.sink is not None:
        model.add(sinks[args.sink]==1)
    if args.acyclic:
        all_comps = set(outs.values()) | set(ins.values())
        routes = [(outs[a],ins[b],f) for (a,b),f in arcs.items()]
        routes.extend((0,ins[b],f) for b,f in sources.items())
        routes.extend((outs[a],0,f) for a,f in sinks.items())
        routes.extend((0,k,1) for k in all_comps-set(ins.values()))
        routes.extend((k,0,1) for k in all_comps-set(outs.values()))
        model.add_multiple_circuit(routes)
    if args.pin_hh:
        pinned=[tuple(e) for e in json.loads(args.pin_hh.read_text())['hh_edges']]
        for edge in pinned:model.add(arcs[edge] == 1)
    if args.hint:
        suggested = {tuple(e) for e in json.loads(args.hint.read_text())['hh_edges']}
        suggested -= set(additional)
        assert suggested <= arcs.keys()
        for e,flag in arcs.items():model.add_hint(flag, e in suggested)
        for v,flag in sources.items():model.add_hint(flag, v not in {b for a,b in suggested})
        for v,flag in sinks.items():model.add_hint(flag, v not in {a for a,b in suggested})
    assert not model.validate(),model.validate()
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=args.seconds
    solver.parameters.num_search_workers=args.threads
    solver.parameters.random_seed=args.seed
    report={'C':width,'bridge_variant':args.variant,'hh_arcs':len(arcs),'enforce_acyclic':args.acyclic,'seconds':args.seconds,'threads':args.threads,'forced_source':args.source,'forced_sink':args.sink,'seed':args.seed,'fixed_packets':args.packets,'maximize_coverage':args.maximize,'channel_primes':args.channel_primes}
    print(report,flush=True)
    class Incumbent(cp_model.CpSolverSolutionCallback):
        def __init__(self):
            super().__init__();self.best=-1
        def on_solution_callback(self):
            chosen=[edge for edge,flag in arcs.items() if self.value(flag)]
            if len(chosen)<=self.best:return
            assert not pole_table(fixed+chosen)
            if args.acyclic:assert not cycle_sets(bulk+fixed+chosen)
            self.best=len(chosen)
            record={'hh_count':len(chosen)+len(additional),'hh_edges':additional+chosen,'seconds':self.wall_time}
            args.output.with_suffix('.incumbent.json').write_text(json.dumps(record)+'\n')
            print('incumbent',len(chosen)+len(additional),self.wall_time,flush=True)
    status=solver.solve(model,Incumbent() if args.maximize else None)
    report.update(status=solver.status_name(status),statistics=solver.response_stats())
    if status in {cp_model.FEASIBLE,cp_model.OPTIMAL}:
        chosen=[edge for edge,flag in arcs.items() if solver.boolean_value(flag)]
        cap=fixed+chosen
        report['hh_count']=len(chosen)
        if args.maximize and len(chosen)<len(outs)-1:
            report['partial_hh_edges']=chosen
            args.output.write_text(json.dumps(report,indent=2)+'\n');print(report['status'],flush=True)
            return
        assert not pole_table(cap)
        cycles=cycle_sets(bulk+cap)
        report['cycles']=[list(cycle) for cycle in cycles]
        artifact={'C':width,'source':next(v for v,f in sources.items() if solver.boolean_value(f)),'sink':next(v for v,f in sinks.items() if solver.boolean_value(f)),'edges':cap}
        report['integral_assignment']=artifact
        if not cycles:
            (args.output.parent/'upper-candidate.json').write_text(json.dumps(artifact)+'\n')
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(report['status'],flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',required=True,type=Path)
    p.add_argument('--variant',choices=sorted(BRIDGES),default='f4')
    p.add_argument('--seconds',type=int,default=300)
    p.add_argument('--threads',type=int,default=2)
    p.add_argument('--seed',type=int,default=103)
    p.add_argument('--source',type=int)
    p.add_argument('--sink',type=int)
    p.add_argument('--acyclic',action='store_true')
    p.add_argument('--packets',nargs='+',type=int)
    p.add_argument('--fixed-hh',type=Path)
    p.add_argument('--maximize',action='store_true')
    p.add_argument('--hint',type=Path)
    p.add_argument('--channel-primes',action='store_true')
    p.add_argument('--pin-hh',type=Path)
    p.add_argument('--min-hh',type=int,default=0)
    run(p.parse_args())
