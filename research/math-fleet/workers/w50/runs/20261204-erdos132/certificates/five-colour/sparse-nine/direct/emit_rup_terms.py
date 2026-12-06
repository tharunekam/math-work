"""Emit an ordinary Lean proof for every positive-hint RUP inference.

The prover is an untrusted front-end. Every learned clause becomes an ordinary
theorem whose proof applies previously proved clauses to explicit Boolean facts.
The initial word is emitted in full, including original DIMACS clauses that the
trimmed refutation does not use. A change to a literal in an antecedent must
typecheck against this exact input before it can discharge the conclusion.
"""
from pathlib import Path
import argparse

def read_cnf(path):
    clauses=[]
    header=None
    for line in path.read_text().splitlines():
        if not line or line.startswith('c'): continue
        if line.startswith('p '):
            _,style,nvars,nrows=line.split(); assert style=='cnf'
            header=int(nvars),int(nrows);continue
        words=list(map(int,line.split())); assert words[-1]==0
        clauses.append(words[:-1])
    assert header and header[1]==len(clauses)
    assert all(0<abs(x)<=header[0] for row in clauses for x in row)
    return clauses

def encode(x):
    return 2*(abs(x)-1)+int(x>0)

def packed(clause,base):
    value=0
    for x in reversed(clause):value=value*base+encode(x)
    return value

def kind(x):
    return 'true' if x>0 else 'false'

def generate(cnf,proof,out,namespace):
    clauses=read_cnf(cnf); initial=len(clauses)
    base=1<<max(1,max(encode(l) for row in clauses for l in row).bit_length())
    lines=['module','public import Init','public section','namespace '+namespace,
    'set_option maxRecDepth 100000','set_option maxHeartbeats 0',
    '@[expose] def digits (w : Nat) : Nat → List Nat',
    '  | 0 => []',f'  | n+1 => w%{base} :: digits (w/{base}) n',
    '@[expose] def clause (v : Nat → Bool) : List Nat → Prop','  | [] => False',
    '  | x::xs => (v (x/2) = decide (x%2=0)) → clause v xs',
    'private theorem forcedTrue {b : Bool} (h : b = false → False) : b = true := by cases b <;> simp_all',
    'private theorem forcedFalse {b : Bool} (h : b = true → False) : b = false := by cases b <;> simp_all',
    '']
    for j in range(0,initial,32):
        part=clauses[j:j+32]
        lines.append(f'@[expose] def base{j//32} : Nat → List Nat')
        for i,row in enumerate(part):lines.append(f'  | {i} => digits {packed(row,base)} {len(row)}')
        lines.append('  | _ => []')
    lines+=['@[expose] def input : Nat → Nat → List Nat']
    for j in range(0,initial,32):lines.append(f'  | {j//32} => base{j//32}')
    lines+=['  | _ => fun _ => []',
    f'@[expose] def Satisfies (v : Nat → Bool) := ∀ i, i < {initial} → clause v (input (i/32) (i%32))','']
    last=None;usedInitial=set(); total_units=0;max_units=0
    for line in proof.read_text().splitlines():
        z=list(map(int,line.split()));j=z[0];p=z.index(0,1)
        row=z[1:p];hints=z[p+1:-1]
        assert z[-1]==0 and j==len(clauses)+1 and hints and all(0<i<j for i in hints)
        assert len(set(map(abs,row)))==len(row)
        comment=f'-- Original trimmed LRAT clause {j}, with {len(hints)} antecedents.'
        lines += [comment,f'private theorem learned{j} {{v : Nat → Bool}} (h : Satisfies v) : clause v (digits {packed(row,base)} {len(row)}) := by']
        assignments={}
        if row:
            names=[f'a{i}' for i in range(len(row))]
            lines.append('  intro '+' '.join(names))
            assignments.update({-x:n for x,n in zip(row,names)})
        for hi,src in enumerate(hints):
            leaf=clauses[src-1]
            assert not any(x in assignments for x in leaf), (j,hi,src,'old clause already true')
            unknown=[x for x in leaf if -x not in assignments]
            assert len(unknown)==int(hi+1!=len(hints)), (j,hi,unknown)
            if src<=initial:
                function=f'h {src-1} (by decide)'
                usedInitial.add(src)
            else:function=f'learned{src} h'
            args=' '.join(assignments[-x] if -x in assignments else 'opp' for x in leaf)
            expr='('+function+')'+(' '+args if args else '')
            if unknown:
                x=unknown[0];nb=f'u{hi}'
                forced='forcedTrue' if x>0 else 'forcedFalse'
                lines.append(f'  have {nb} : v {abs(x)-1} = {kind(x)} := {forced} (fun opp => {expr})')
                assignments[x]=nb
            else:lines.append('  exact '+expr)
        lines.append('');clauses.append(row);last=j;total_units+=len(hints)-1;max_units=max(max_units,len(hints)-1)
    assert last and not clauses[-1]
    lines += [f'theorem unsat (v : Nat → Bool) : ¬ Satisfies v := fun h => learned{last} h',
    'end '+namespace,'#print axioms '+namespace+'.unsat','']
    out.write_text('\n'.join(lines))
    print(dict(initial=initial,used_initial=len(usedInitial),derived=len(clauses)-initial,units=total_units,
               max_units=max_units,output_bytes=out.stat().st_size),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('cnf',type=Path);parser.add_argument('proof',type=Path)
    parser.add_argument('out',type=Path);parser.add_argument('--namespace',default='Erdos132.SparseKernelRUP')
    args=parser.parse_args();generate(args.cnf,args.proof,args.out,args.namespace)
