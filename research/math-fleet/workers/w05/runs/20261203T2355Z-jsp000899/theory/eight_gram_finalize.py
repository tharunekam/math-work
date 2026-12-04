"""Assemble the exact cubic-rank and rationality checks for all eight-site words."""
from collections import Counter
from pathlib import Path
from sympy import symbols,prod,groebner,QQ,Poly
from eight_gram_exact import rows,mons
import json,sys

def classify(gram,exact):
    g=[l.split() for l in Path(gram).read_text().splitlines()]
    products={a['word']:a['product'] for a in map(json.loads,Path(exact).read_text().splitlines())}
    assert len(g)==len(set(v[0] for v in g))==6806
    counts=Counter();extra=[]
    for word,r,b,piv in g:
        if int(r)+int(b)==35:
            counts['spanned_by_binary_evaluations']+=1
            continue
        if products.pop(word) is not None:
            counts['explicit_product_in_Q_rowspan']+=1
            continue
        # Recompute the displayed lex consequence directly from the integer
        # rows of minors used by the earlier rank calculation.
        data=rows(word,list(map(int,piv.rstrip(',').split(','))))
        a,b,c,d=symbols('a b c d');lam=(1,a,b,c,d)
        mon=[prod(lam[i] for i in t) for t in mons]
        G=groebner([sum(k*v for k,v in zip(row,mon)) for row in data],a,b,c,d,domain=QQ,order='lex')
        assertion=(d-1)**2*(16*d*d-12*d+1)
        assert G.reduce(assertion)[1]==0
        assert Poly(16*d*d-12*d+1,d,domain=QQ).ground_roots()=={}
        extra.append({'word':word,'excluded_fifth_label_polynomial':'(d-1)^2*(16*d^2-12*d+1)'})
        counts['rational_fifth_label_impossible']+=1
    assert not products and len(extra)==1 and sum(counts.values())==6806
    return {'canonical_words':len(g),'exclusions':dict(counts),'last_exception':extra}

if __name__=='__main__':print(json.dumps(classify(*sys.argv[1:]),sort_keys=True))
