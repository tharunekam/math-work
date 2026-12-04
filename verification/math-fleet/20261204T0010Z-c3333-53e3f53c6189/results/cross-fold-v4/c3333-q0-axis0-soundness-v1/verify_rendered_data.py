#!/usr/bin/env python3
"""Independent readback of emitted Lean literals; does not import the generator."""
import hashlib,json,re
from collections import Counter
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent

def sha(b):return hashlib.sha256(b).hexdigest()
def read(name,pin):
 b=(ROOT/name).read_bytes();assert sha(b)==pin,name;return b
def lits(text):return [int(n)*(1 if sign=='true' else -1) for n,sign in re.findall(r'\((\d+), (true|false)\)',text)]

def check():
 if not __debug__:raise RuntimeError('Use without Python optimization')
 src=(HERE/'Q0Axis0Soundness35Review.lean').read_text();assert sha(src.encode())=='25ce456037d1ee206e68e861e4f8bafdb662c47d30ac3ce5e9c0725f143fe3e4'
 assert re.findall(r'^import (\S+)',src,re.M)==['SignedGateAssembly35Review']
 assert 'CounterGatesReview.bit (literalValue assign lit)' in src
 net=json.loads(read('c3333-counter-network-review/networks.json','80a511b974a30bb6f86a1878036af2cc8e10c41104609c75ebc881ec2701b0ad'))[2]
 gs=[json.loads(s) for s in read('c3333-counter-network-review/gates.jsonl','5d3f7906d3111ef4c16cb5a087dbdf523626833ee9c5a5b75b0dd6233cdc187f').splitlines()][129:175]
 cnf=read('c3333-direct-rup-witnesses/base.cnf','b25a92d87681181f5fe6658f9eacc64efd7fd1280ef8e2c8a7dba06022a74906')
 lines=[x for x in cnf.splitlines() if x and not x.startswith((b'p',b'c'))];base=b'p cnf 11258 75228\n'+b'\n'.join(lines[:75228])+b'\n'
 assert sha(base)=='b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de'
 blk=lines[62338:62967];rows=[list(map(int,line.split()))[:-1] for line in blk]
 assert (HERE/'q0-axis0-block.cnf').read_bytes()==b'p cnf 9500 629\n'+b'\n'.join(blk)+b'\n'
 def decl(n):
  m=re.search(r'^def '+re.escape(n)+r'\b.*?(?=\n\n)',src,re.M|re.S);assert m,n;return m.group()
 for n,target in [('q0Axis0Formula',rows),('axisUnits',rows[-6:])]:
  cs=[x.strip().removesuffix(',') for x in decl(n).splitlines() if x.strip().startswith('[(')]
  assert len(cs)==len(target) and all(re.fullmatch(r'\[\(\d+, (?:true|false)\)(?:, \(\d+, (?:true|false)\))*\]',x) for x in cs)
  assert [lits(x) for x in cs]==target
 fronts=[net['initial_signed_literals']];coeffs=Counter();constant=0
 for lev in range(5):
  g=[a for a in gs if a['input_level']==lev];ls=[x.strip() for x in decl('axisLevel'+str(lev)).splitlines() if x.strip().startswith(('.full ','.half '))]
  assert len(ls)==len(g)
  for line,gate in zip(ls,g):
   assert line.startswith('.'+gate['kind']+' ') and lits(line)==gate['inputs']+[gate['sum_output'],gate['carry_output']]
   # Interpret occurrence -v as 1-x_v and +v as x_v.
   for v,c in [(x,2**lev) for x in gate['inputs']]+[(gate['sum_output'],-2**lev),(gate['carry_output'],-2**(lev+1))]:
    if v<0:constant+=c
    coeffs[abs(v)]+=c*(1 if v>0 else -1)
  fronts.append([x['carry_output'] for x in g])
 for j,front in enumerate(fronts):
  d=decl('q0Axis0InputSum' if j==0 else 'axisFrontier'+str(j));assert lits(d)==front and d.count('signedBit assign ')==len(front)
 out=decl('axisOutputValue');assert lits(out)==net['output_bits_low_to_high'] and [int(x) for x in re.findall(r'(\d+) \* signedBit',out)]==[2,4,8,16,32]
 boundary=Counter()
 for v in fronts[0]:boundary[abs(v)]+=1 if v>0 else -1
 for j,v in enumerate(net['output_bits_low_to_high']):boundary[v]-=2**j
 assert constant==24 and {k:v for k,v in coeffs.items() if v}=={k:v for k,v in boundary.items() if v}
 assert not any(coeffs[i] for i in range(9409,9501) if i not in net['output_bits_low_to_high'])
 u=[r[0] for r in rows[-6:]];assert u==[9455,-9479,-9491,9497,9499,-9500] and sum(2**j for j,x in enumerate(u) if x>0)==25
 n=re.findall(r'^theorem (\w+)',src,re.M);assert len(n)==10 and n==re.findall(r'^#print axioms (\w+)',src,re.M)
 assert re.search(r'theorem axis_exact_twenty_five \(assign : ℕ → Bool\)\s+\(satisfied : q0Axis0Formula.eval assign = true\) : q0Axis0InputSum assign = 25 := by',src)
 assert 'List.cons_append, List.nil_append' in src and 'List.foldr_cons, List.foldr_nil' in src and 'Array.toList_map] <;> rfl' in src
 return {'kind':'independent_parser_of_emitted_q0_axis0_Lean_literals','passed':True,'source_sha256':sha(src.encode()),'parsed_exact_CNF_rows':629,'parsed_ordered_gates':46,'parsed_frontier_lengths':[len(f) for f in fronts],'parsed_signed_input_occurrences':len(fronts[0]),'parsed_distinct_boundary_variables':len(set(map(abs,fronts[0]))),'weighted_affine_constant':constant,'intermediate_auxiliary_coefficients_cancelled':86,'parsed_exact_six_units':u,'implied_bit_value':25,'theorem_report_pairs':10,'lean_compiled':False,'kernel_checked':False,'sampled_assignments':0,'solver_executed':False,'physical_or_extension_claim':False,'official_checked':False,'full_root_accepted':False}

if __name__=='__main__':print(json.dumps(check(),indent=2))
