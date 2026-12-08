"""Finite restricted star search using the distribution's preinstalled Z3 C library.

A positive search asks for a hole at the origin and forbids every opposite-only
square, as in the Q6/Q7 examples. C4-freeness and *every* star exchange are exact.
The optional edge lower bound restricts the search further. Solver timeout means unknown.
"""
import argparse
import ctypes
import itertools
import re
from screen_glues import star_outcomes


def z3_context():
    z=ctypes.CDLL('/usr/lib/x86_64-linux-gnu/libz3.so.4')
    for name,sig,out in [('Z3_mk_config',[],ctypes.c_void_p),('Z3_mk_context',[ctypes.c_void_p],ctypes.c_void_p),('Z3_eval_smtlib2_string',[ctypes.c_void_p,ctypes.c_char_p],ctypes.c_char_p)]:
        fn=getattr(z,name);fn.argtypes=sig;fn.restype=out
    context=z.Z3_mk_context(z.Z3_mk_config())
    def query(s):return z.Z3_eval_smtlib2_string(context,s.encode()).decode().strip()
    return query


def formula(n, edges_min, milliseconds, fixed=(), no_opposites=True, require_positive=True):
    lines=[f'(set-option :timeout {milliseconds})']
    def edge(v,d):return f'e{v & ~(1<<d)}_{d}'
    def op(name,args):
        args=list(args)
        if len(args)==1:return args[0]
        if not args:return {'or':'false','and':'true'}[name]
        return '('+name+' '+' '.join(args)+')'
    def neg(x):return f'(not {x})'
    def assert_(x):lines.append(f'(assert {x})')
    def threshold(k,x):return 'true' if k<=0 else ('false' if len(x)<k else f'((_ at-least {k}) '+ ' '.join(x)+')')
    def symbol(name,term):lines.append(f'(define-fun {name} () Bool {term})');return name
    vs=range(1<<n)
    all_edges=[edge(v,d) for v in vs for d in range(n) if v&(1<<d)==0]
    for x in all_edges:lines.append(f'(declare-const {x} Bool)')
    if edges_min:assert_(threshold(edges_min,all_edges))
    for d,v,present in fixed:assert_(edge(v,d) if present else neg(edge(v,d)))
    empties, no_opp=[],[]
    for i,j in itertools.combinations(range(n),2):
        for v in vs:
            if v&((1<<i)|(1<<j)):continue
            a,b,c,d=edge(v,i),edge(v^(1<<j),i),edge(v,j),edge(v^(1<<i),j)
            assert_(neg(op('and',(a,b,c,d))))
            e=op('and',(neg(a),neg(b),neg(c),neg(d)))
            if require_positive and i==0 and j==1 and not v:assert_(e)
            opp=op('or',(op('and',(a,b,neg(c),neg(d))),op('and',(neg(a),neg(b),c,d))))
            if no_opposites:assert_(neg(opp))
            else:empties.append(e);no_opp.append(neg(opp))
    if require_positive and not no_opposites:assert_(threshold(len(empties)+1,empties+no_opp))
    for v in vs:
        star=[edge(v,d) for d in range(n)]
        conflicts={(i,j):symbol(f'c{v}_{i}_{j}',op('and',(edge(v^(1<<i),j),edge(v^(1<<j),i))))
                   for i,j in itertools.combinations(range(n),2)}
        unspent=[neg(symbol(f'z{v}_{i}_{j}',op('and',(star[i],edge(v^(1<<i),j)))))
                 for i in range(n) for j in range(n) if i!=j]
        for k in range(1,n+1):
            bigger=symbol(f'larger{v}_{k}',threshold(k+1,star))
            equal=symbol(f'enough{v}_{k}',threshold(k,star))
            for p,subset in enumerate(itertools.combinations(range(n),k)):
                illegal=op('or',(conflicts[i,j] for i,j in itertools.combinations(subset,2)))
                guard=symbol(f'guard{v}_{k}_{p}',illegal)
                assert_(op('or',(guard,equal)))
                cost=[edge(v^(1<<i),j) for i in subset for j in range(n) if i!=j]
                assert_(op('or',(guard,bigger,threshold(n*(n-1),cost+unspent))))
    return '\n'.join(lines), all_edges


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n',type=int);p.add_argument('min_edges',type=int);p.add_argument('seconds',type=int);p.add_argument('--all-defects',action='store_true');args=p.parse_args()
    query=z3_context();s,vs=formula(args.n,args.min_edges,1000*args.seconds,no_opposites=not args.all_defects)
    print('n',args.n,'min_edges',args.min_edges,'allow_opposites',args.all_defects,'constraints',s.count('(assert '),flush=True)
    status=query(s+'\n(check-sat)');print(status,flush=True)
    if status=='sat':
        vals=query('(get-value ('+' '.join(vs)+'))'); graph=[0]*args.n
        for v,d,b in re.findall(r'\(e(\d+)_(\d+) (true|false)\)',vals):
            v=int(v);d=int(d)
            if b=='true':graph[d]|=1<<((v&((1<<d)-1))|((v>>(d+1))<<d))
        outcomes=list(star_outcomes(graph));assert all(delta==0 and dc==0 for _,_,delta,dc,_ in outcomes)
        print('masks',*[hex(x) for x in graph],'E,D',outcomes[0][:2])
    elif status=='unknown':print(query('(get-info :reason-unknown)'))
