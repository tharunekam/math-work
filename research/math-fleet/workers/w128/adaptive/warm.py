"""Explore weighted affine-window proofs while reusing the LP basis between branches.

Every proposed leaf is independently validated with Python integers. The LP
produces the multipliers and chooses branch positions; Lean checks the theorem.
"""
from collections import Counter
from pathlib import Path
from time import monotonic
import argparse
import json
import numpy as np
from scipy.optimize._highspy import _core as highs
from scipy.sparse import csr_matrix
from bench import prepare


class Solver:
    def __init__(self, length, cap, bank, limit):
        self.n = length
        self.goal = cap + 1
        self.limit = limit
        self.rows = prepare(length, bank)
        self.stats = Counter()
        self.all_bits = (1 << length) - 1
        self.caps = np.asarray([width - holes for _, width, holes, _, _ in self.rows])
        self.matrix = csr_matrix([
            [int(mask >> j & 1) for j in range(length)] for mask, *_ in self.rows
        ], dtype=float).tocsc()
        self.solver = highs._Highs()
        for k,v in [('output_flag',False),('threads',1),('presolve','off'),('solver','simplex')]:
            self.solver.setOptionValue(k,v)
        problem = highs.HighsLp()
        problem.num_col_ = length
        problem.num_row_ = len(self.rows)
        problem.col_cost_ = -np.ones(length)
        problem.col_lower_ = np.zeros(length)
        problem.col_upper_ = np.ones(length)
        problem.row_lower_ = np.full(len(self.rows),-highs.kHighsInf)
        problem.row_upper_ = self.caps.astype(float)
        mat = highs.HighsSparseMatrix()
        mat.num_col_ = length
        mat.num_row_ = len(self.rows)
        mat.format_ = highs.MatrixFormat.kColwise
        mat.start_, mat.index_, mat.value_ = self.matrix.indptr, self.matrix.indices, self.matrix.data
        problem.a_matrix_ = mat
        self.solver.passModel(problem)

    def dual(self,marginals,denom,yes,no):
        prices = np.rint(-marginals * denom).astype(np.int64)
        coeff = (self.matrix.T @ prices).astype(np.int64)
        total = int(prices @ self.caps)
        diff = np.asarray([int(denom-c) for c in coeff])
        total += sum(max(0,v) for i,v in enumerate(diff) if not (no>>i&1))
        total -= sum(max(0,-v) for i,v in enumerate(diff) if yes>>i&1)
        leaf = ('l',denom,[(int(i),int(prices[i])) for i in prices.nonzero()[0]])
        return total, diff, leaf

    def branch(self, i, sign, yes, no, base):
        self.solver.changeColBounds(i, sign, sign)
        self.solver.setBasis(base)
        tree = self.visit(yes | (sign << i), no | ((1-sign) << i))
        self.solver.changeColBounds(i, 0., 1.)
        return tree

    def visit(self,yes,no):
        self.stats['nodes'] += 1
        if self.stats['nodes'] > self.limit:
            raise TimeoutError
        self.solver.run()
        status = self.solver.getModelStatus()
        if status == highs.HighsModelStatus.kInfeasible:
            for i,(mask,w,holes,_,_) in enumerate(self.rows):
                if (mask & yes).bit_count() > w - holes:
                    self.stats['direct']+=1
                    return ('c',i)
            raise ValueError('missing direct infeasibility certificate')
        if status != highs.HighsModelStatus.kOptimal:
            raise ValueError(status)
        sol = self.solver.getSolution()
        m = np.asarray(sol.row_dual)
        value = -self.solver.getObjectiveValue()
        if value < self.goal - 1.e-7:
            for denom in [1,2,3,4,6,8,12,24,60,120,1024,10000,1000000]:
                rhs,_,leaf = self.dual(m,denom,yes,no)
                if rhs < self.goal * denom:
                    self.stats['dual'] += 1
                    return leaf
            raise ValueError('exact dual rounding did not close a feasible LP leaf')
        # If the old exact dual already rejects one value of a variable, keep
        # that receipt and recurse only into the other child.
        base = self.solver.getBasis()
        if value <= self.goal+1.01:
            denom=10000
            rhs,diff,leaf=self.dual(m,denom,yes,no)
            cost = rhs - self.goal * denom
            feasible = [(abs(int(x)),i,int(x>0)) for i,x in enumerate(diff)
                        if not ((yes|no)>>i&1) and abs(x)>cost]
            if feasible:
                _,i,sign=max(feasible)
                self.stats['forced']+=1
                other=self.branch(i,sign,yes,no,base)
                return ('s',i,other,leaf) if sign else ('s',i,leaf,other)
        candidates=[(abs(x-.5),i) for i,x in enumerate(sol.col_value) if 1.e-7<x<1-1.e-7]
        if not candidates:
            raise ValueError('integral counterexample')
        _,i=min(candidates)
        on=self.branch(i,1,yes,no,base)
        off=self.branch(i,0,yes,no,base)
        return ('s',i,on,off)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('n',type=int);parser.add_argument('b',type=int)
    parser.add_argument('--bank',default='verified');parser.add_argument('--limit',type=int,default=5000)
    opts=parser.parse_args()
    solver=Solver(opts.n,opts.b,opts.bank,opts.limit)
    start=monotonic()
    try:
        t=solver.visit(0,0);complete=True
    except TimeoutError:
        complete=False
    result={'n':opts.n,'upper':opts.b,'bank':opts.bank,'complete':complete,
            'elapsed':round(monotonic()-start,3),'stats':dict(solver.stats)}
    print(json.dumps(result),flush=True)
    if complete:
        target=Path(__file__).parent/f'warm-{opts.n}-{opts.b}-{opts.bank}.json'
        target.write_text(json.dumps(t,separators=(',',':')))
