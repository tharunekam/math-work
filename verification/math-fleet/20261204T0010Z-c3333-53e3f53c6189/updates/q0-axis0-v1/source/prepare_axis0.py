#!/usr/bin/env python3
"""Generate/read back just the saved NW axis-0 counter, without any SAT or Lean call."""
import argparse
import hashlib
import json
import re
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PLAN = 'NEXT-CONCRETE-NETWORK-PLAN.json'
NETWORKS = 'c3333-counter-network-review/networks.json'
GATES = 'c3333-counter-network-review/gates.jsonl'
SCHEMAS = 'c3333-counter-gates-review-v2/gate-tables.json'
COUNTER_SOURCE = 'c3333-counter-gates-review/counter-class-source.py'
DIMACS = 'c3333-direct-rup-witnesses/base.cnf'
SIGNED = 'c3333-signed-gate-assembly-review-v2/SignedGateAssembly35Review.lean'
COUNTER = 'c3333-counter-gates-review-v2/CounterGates35Review.lean'
WEIGHTED = 'c3333-weighted-network-review-v4/WeightedNetwork35Review.lean'
RECEIPT = 'bridge-observations/47289533678/recovered/research-helper-receipt.json'
INTEGRITY = 'bridge-observations/47289533678/artifact-integrity.json'
PINS = {
    PLAN: '76d2233a21db607da9ab1919a92c6edf9127d3cfb3b4b2d11f1e97f68446cf4a',
    NETWORKS: '80a511b974a30bb6f86a1878036af2cc8e10c41104609c75ebc881ec2701b0ad',
    GATES: '5d3f7906d3111ef4c16cb5a087dbdf523626833ee9c5a5b75b0dd6233cdc187f',
    SCHEMAS: 'dafe432d0fb27c1efbec48bbd459d6cc6d4d45b009216cd136b7bbb52280d400',
    COUNTER_SOURCE: '7a42599a033266fe349080b436691f30215a63f3b13812ce3086ec0608a669a1',
    DIMACS: 'b25a92d87681181f5fe6658f9eacc64efd7fd1280ef8e2c8a7dba06022a74906',
    SIGNED: '476a78faecb4e67ba4836b6d0e5242750a40ddc5f885eaef35294283cf1e91db',
    COUNTER: '67fd6a5e06be07460ffdb38485f6a6ad1313b53b7ae14386c64ba641a106a374',
    WEIGHTED: 'fa54ee2fdae0f1dd873ed71444dd7fd26ae4573cc3d3222b1b5fb96719f6e628',
    RECEIPT: 'a0580f91db746a7ad565638ca8f3b6253ae4de337e60ce6e0d6acac22ff9d346',
    INTEGRITY: 'c0864d13875109b7998979a319d4a6a13c2409d915875936ef4b0dc71ca25b64',
}
BASE_SHA = 'b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de'
NAMES = [f'axis_level_{i}_conservation' for i in range(5)] + [
    'axis_gates_conservation', 'axis_formula_eq', 'axis_units_iff', 'axis_units_value', 'axis_exact_twenty_five']


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encoded(obj):
    return (json.dumps(obj, ensure_ascii=False, indent=2) + '\n').encode()


def signed(value):
    assert isinstance(value, int) and value != 0
    return f"({abs(value)}, {'true' if value > 0 else 'false'})"


def gate_expr(gate):
    return '.' + gate['kind'] + ' ' + ' '.join(signed(v) for v in gate['inputs'] + [gate['sum_output'], gate['carry_output']])


def bit(value):
    return 'signedBit assign ' + signed(value)


def data():
    raw = {path: (ROOT / path).read_bytes() for path in PINS}
    for path, value in raw.items():
        assert sha(value) == PINS[path], path
    net = json.loads(raw[NETWORKS])[2]
    plan = json.loads(raw[PLAN])['smallest_candidate']
    gates = [json.loads(line) for line in raw[GATES].splitlines()][129:175]
    assert net['network_index'] == 2 and net['label'] == plan['label'] == 'q0_axis0'
    assert net['quadrant'] == net['axis'] == 0 and net['exact_target'] == 25
    assert net['gate_index_range_zero_based'] == [129, 175]
    assert net['initial_max_id'] == 9408 and net['final_max_id'] == 9500
    inputs, outputs = net['initial_signed_literals'], net['output_bits_low_to_high']
    assert inputs == plan['initial_literals'] and outputs == plan['output_bits_low_to_high']
    assert len(inputs) == 49 and len(set(map(abs, inputs))) == 43
    assert sum(v > 0 for v in inputs) == 25 and sum(v < 0 for v in inputs) == 24
    assert all(abs(v) <= 9150 for v in inputs)
    assert Counter({k: c for k,c in Counter(inputs).items() if c > 1}) == Counter({3128:2,3129:3,-3123:3,-3124:2})
    assert outputs == [9455, 9479, 9491, 9497, 9499, 9500]
    assert net['gate_clause_rows_inclusive'] == [62339, 62961] and net['exact_unit_rows_inclusive'] == [62962, 62967]
    all_lines = raw[DIMACS].splitlines()
    assert all_lines[0] == b'p cnf 18642 296256'
    lines = [line for line in all_lines if line and not line.startswith((b'p', b'c'))]
    assert len(lines) == 296256
    base = b'p cnf 11258 75228\n' + b'\n'.join(lines[:75228]) + b'\n'
    assert sha(base) == BASE_SHA and len(base) == 1208041
    block_lines = lines[62338:62967]
    rows = [list(map(int,line.split())) for line in block_lines]
    assert len(rows) == 629 and all(row[-1] == 0 and 0 not in row[:-1] for row in rows)
    rows = [row[:-1] for row in rows]
    schemas = {g['gate']:g['clauses'] for g in json.loads(raw[SCHEMAS])['gates']}
    assert len(schemas['full']) == 14 and len(schemas['half']) == 7
    reproduced = []
    levels = [[] for _ in range(5)]
    for offset, g in enumerate(gates):
        assert g['network_index'] == 2 and g['network_label'] == 'q0_axis0' and g['gate_index'] == offset + 129
        before = 9408 + 2*offset
        assert g['allocator_before'] == before and g['allocator_after'] == before + 2
        assert [g['sum_output'],g['carry_output']] == [before + 1,before + 2]
        assert all(0 < abs(v) <= before for v in g['inputs'])
        assert len(g['inputs']) == {'full':3,'half':2}[g['kind']]
        lev = g['input_level']; assert 0 <= lev < 5
        assert g['sum_level'] == lev and g['carry_level'] == lev+1 and g['telescoping_weight'] == 2**lev
        levels[lev].append(g)
        subs = g['inputs'] + [g['sum_output'], g['carry_output']]
        expanded = [[subs[abs(v)-1] * (1 if v>0 else -1) for v in clause] for clause in schemas[g['kind']]]
        start, stop = g['base_clause_rows_inclusive']
        assert start == 62339 + len(reproduced) and stop == start+len(expanded)-1
        assert rows[start-62339:stop-62338] == expanded
        reproduced.extend(expanded)
    assert sum(levels, []) == gates and [len(group) for group in levels] == [24,12,6,3,1]
    assert Counter(g['kind'] for g in gates) == {'full':43,'half':3}
    assert len(reproduced) == 623
    units = [[idx if (25 >> j)&1 else -idx] for j,idx in enumerate(outputs)]
    assert units == net['exact_units'] == plan['output_units'] == rows[623:]
    assert reproduced + units == rows

    # Use the counter's actual last-in/first-out consumption, not only a set of variables.
    frontiers, level_review = [list(inputs)], []
    for lev, group in enumerate(levels):
        bucket, carries, rel = list(frontiers[-1]), [], Counter()
        for g in group:
            if g['kind'] == 'full':
                taken = [bucket.pop() for _ in range(3)]
            else:
                assert len(bucket) == 2
                taken = bucket.copy()  # CounterCNF.half_adder(*row) keeps the two in row order.
                bucket.clear()
            assert taken == g['inputs']
            bucket.append(g['sum_output']); carries.append(g['carry_output'])
            rel.update(g['inputs']); rel[g['sum_output']]-=1;rel[g['carry_output']]-=2
        assert bucket == [outputs[lev]]
        boundary=Counter(frontiers[-1]);boundary[outputs[lev]]-=1
        for v in carries: boundary[v]-=2
        assert {k:v for k,v in rel.items() if v} == {k:v for k,v in boundary.items() if v}
        level_review.append({'level':lev,'input_occurrences':len(frontiers[-1]),'gate_count':len(group),
                             'leftover_bit':outputs[lev],'carry_occurrences':len(carries),
                             'signed_occurrence_coefficient_equality':True})
        frontiers.append(carries)
    assert frontiers[-1] == [9500]
    rc,integ=json.loads(raw[RECEIPT]),json.loads(raw[INTEGRITY])
    assert rc['helper_check_passed'] is True and rc['module_count']==6 and rc['theorem_count']==65
    assert integ['integrity_passed'] is True and integ['hosted_helper_check_passed'] is True
    assert integ['raw_receipt_sha256']==PINS[RECEIPT] and integ['run_id']==47289533678
    ledger={m['module']:m for m in rc['compile_ledger']['modules']}
    for name,path in [('SignedGateAssembly35Review',SIGNED),('CounterGates35Review',COUNTER),('WeightedNetwork35Review',WEIGHTED)]:
        assert ledger[name]['kernel_compile_success'] is True and ledger[name]['source_sha256']==PINS[path]
    return raw, net, gates, levels, frontiers, rows, block_lines, level_review


def render(raw, net, gates, levels, fronts, rows):
    s = '''import SignedGateAssembly35Review

/-!
Soundness of the exact NW axis-0 count block (rows 62339–62967). The original
49 signed input occurrences include repetitions. Every term uses the signed
literal's truth value. This source is uncompiled. The endpoint concerns a
Boolean assignment satisfying these 629 rows; it does not identify physical
inputs, construct auxiliary values or prove the full target.
-/

open Std.Sat
open Packing35.SignedGateAssemblyReview

namespace Packing35.Q0Axis0SoundnessReview

def signedBit (assign : ℕ → Bool) (lit : Signed ℕ) : ℕ :=
  CounterGatesReview.bit (literalValue assign lit)

'''
    for j,group in enumerate(levels):
        s+=f'def axisLevel{j} : List (Gate ℕ) := [\n  '+',\n  '.join(gate_expr(g) for g in group)+'\n]\n\n'
    s+='def axisGates : List (Gate ℕ) :=\n  '+' ++ '.join(f'axisLevel{j}' for j in range(5))+'\n\n'
    def frontier(j): return 'q0Axis0InputSum' if j==0 else f'axisFrontier{j}'
    for j,front in enumerate(fronts):
        s+=f'def {frontier(j)} (assign : ℕ → Bool) : ℕ :=\n  '+' +\n  '.join(bit(v) for v in front)+'\n\n'
    outputs=net['output_bits_low_to_high']
    s+='def axisOutputValue (assign : ℕ → Bool) : ℕ :=\n  '+' +\n  '.join(('' if j==0 else f'{2**j} * ')+bit(v) for j,v in enumerate(outputs))+'\n\n'
    for j,group in enumerate(levels):
        s+=f'theorem axis_level_{j}_conservation (assign : ℕ → Bool)\n    (all : ∀ gate ∈ axisLevel{j}, gate.arithmetic assign) :\n    {frontier(j)} assign = {bit(outputs[j])} + 2 * {frontier(j+1)} assign := by\n'
        for k,g in enumerate(group):
            lhs=' + '.join(bit(v) for v in g['inputs']);rhs=f"{bit(g['sum_output'])} + 2 * {bit(g['carry_output'])}"
            s+=f'  have gate{k} : {lhs} = {rhs} := by\n    exact all ({gate_expr(g)}) (by simp [axisLevel{j}])\n'
        s+=f'  simp only [{frontier(j)}, {frontier(j+1)}]\n  omega\n\n'
    s+='''theorem axis_gates_conservation (assign : ℕ → Bool)
    (satisfied : (assemble axisGates).eval assign = true) :
    q0Axis0InputSum assign = axisOutputValue assign := by
  have all := assemble_arithmetic assign axisGates satisfied
'''
    for j in range(5):
        s+=f'  have level{j} := axis_level_{j}_conservation assign (by\n    intro gate member\n    exact all gate (by simp [axisGates, member]))\n'
    s+='  rw ['+', '.join(f'level{j}' for j in range(5))+']\n  simp only [axisFrontier5, axisOutputValue]\n  omega\n\n'
    for name,clauses in [('axisUnits',rows[623:]),('q0Axis0Formula',rows)]:
        s+=f'def {name} : CNF ℕ :=\n  ⟨#[\n    '+',\n    '.join('['+', '.join(signed(v) for v in c)+']' for c in clauses)+'\n  ]⟩\n\n'
    template=raw[WEIGHTED].decode();begin=template.index('theorem cross_formula_eq :');end=template.index('theorem cross_units_iff ',begin)
    eq=template[begin:end].replace('cross_formula_eq','axis_formula_eq').replace('crossFormula','q0Axis0Formula').replace('crossGates','axisGates').replace('crossUnits','axisUnits').replace('crossLevel','axisLevel')
    assert eq.count('axisLevel4, axisLevel5, List.cons_append')==1
    eq=eq.replace('axisLevel4, axisLevel5, List.cons_append','axisLevel4, List.cons_append')
    assert 'List.foldr_cons, List.foldr_nil' in eq and 'Array.toList_map] <;> rfl' in eq
    s+=eq
    s+='''theorem axis_units_iff (assign : ℕ → Bool) :
    axisUnits.eval assign = true ↔
      assign 9455 = true ∧ assign 9479 = false ∧ assign 9491 = false ∧
      assign 9497 = true ∧ assign 9499 = true ∧ assign 9500 = false := by
  simp only [axisUnits, CNF.eval, ← Array.all_toList, List.all_cons, List.all_nil,
    CNF.Clause.eval_cons, CNF.Clause.eval_nil]
  cases (assign 9455) <;> cases (assign 9479) <;> cases (assign 9491) <;>
    cases (assign 9497) <;> cases (assign 9499) <;> cases (assign 9500) <;> decide

theorem axis_units_value (assign : ℕ → Bool)
    (satisfied : axisUnits.eval assign = true) : axisOutputValue assign = 25 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (axis_units_iff assign).mp satisfied
  simp [axisOutputValue, signedBit, literalValue, CounterGatesReview.bit, h0, h1, h2, h3, h4, h5]

/-- Every satisfying assignment to the exact 629 rows has signed occurrence sum 25. -/
theorem axis_exact_twenty_five (assign : ℕ → Bool)
    (satisfied : q0Axis0Formula.eval assign = true) : q0Axis0InputSum assign = 25 := by
  rw [axis_formula_eq, CNF.eval_append, Bool.and_eq_true] at satisfied
  exact (axis_gates_conservation assign satisfied.1).trans (axis_units_value assign satisfied.2)

'''
    s+='\n'.join('#print axioms '+n for n in NAMES)+'\n\nend Packing35.Q0Axis0SoundnessReview\n'
    return s.encode()


def generated():
    raw,net,gates,levels,fronts,rows,block_lines,checked=data()
    src=render(raw,net,gates,levels,fronts,rows)
    cnf=b'p cnf 9500 629\n'+b'\n'.join(block_lines)+b'\n'
    assert re.findall(rb'^theorem (\w+)',src,re.M) == re.findall(rb'^#print axioms (\w+)',src,re.M) == [x.encode() for x in NAMES]
    assert src.count(b'import ') == 1 and b'import SignedGateAssembly35Review\n' in src
    assert not re.search(rb'\b(?:sorry|admit|native_decide|unsafe|axiom)\b',src)
    semantic={'kind':'q0_axis0_exact_data_and_soundness_source_preparation','status':'UNCOMPILED',
        'source_inputs':[{'path':path,'bytes':len(raw[path]),'sha256':value} for path,value in PINS.items()],
        'base_prefix_sha256':BASE_SHA,'base_variables':11258,'base_clauses':75228,
        'one_based_rows_inclusive':[62339,62967],'gate_rows':[62339,62961],'unit_rows':[62962,62967],
        'zero_based_gate_indices_inclusive':[129,174],'initial_allocator':9408,'fresh_outputs_inclusive':[9409,9500],
        'full_gates':43,'half_gates':3,'gate_clauses':623,'unit_clauses':6,'total_clauses':629,
        'ordered_boundary_occurrences':49,'distinct_boundary_ids':43,'positive_occurrences':25,'negative_occurrences':24,
        'repeated_signed_literals_with_counts':[[3128,2],[3129,3],[-3123,3],[-3124,2]],
        'output_bits_low_to_high':net['output_bits_low_to_high'],'target':25,'exact_units':net['exact_units'],
        'levels':checked,'all_ordered_schema_substitutions_match_DIMACS_rows':True,
        'sole_lean_import':'SignedGateAssembly35Review','previously_checked_basis_run':47289533678,
        'accepted_weighted_formula_equality_proof_used_as_generation_template':True,
        'input_value':'CounterGatesReview.bit (literalValue assign (variable, polarity)) for each occurrence in original order',
        'theorem_names':['Packing35.Q0Axis0SoundnessReview.'+n for n in NAMES],'source_sha256':sha(src),'source_bytes':len(src),'clause_file_sha256':sha(cnf),
        'lean_executed':False,'new_kernel_acceptance':False,'constructive_extension_proved':False,'physical_input_meaning_established':False,
        'solver_used':False,'hosted_request_prepared':False,'official_checked':False,'full_root_accepted':False,'publication_ready':False}
    return {'Q0Axis0Soundness35Review.lean':src,'q0-axis0-block.cnf':cnf,'selected-network.json':encoded(net),
            'selected-gates.jsonl':b''.join(json.dumps(g,separators=(',',':')).encode()+b'\n' for g in gates),
            'DATA-PROVENANCE.json':encoded(semantic)}


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--check',action='store_true');args=parser.parse_args()
    if not __debug__:raise RuntimeError('Python optimization disables the data checks.')
    if not args.check and (HERE/'MANIFEST.json').exists():raise SystemExit('Refusing to overwrite a frozen packet.')
    files=generated()
    for name,content in files.items():
        if args.check: assert (HERE/name).read_bytes()==content,name
        else: (HERE/name).write_bytes(content)
    print(json.dumps({'mode':'reconstruct_and_compare' if args.check else 'prepare','source_bytes':len(files['Q0Axis0Soundness35Review.lean']),
                      'source_sha256':sha(files['Q0Axis0Soundness35Review.lean']),'reports':len(NAMES),'clauses':629,
                      'lean_executed':False,'kernel_checked':False}))


if __name__=='__main__':main()
