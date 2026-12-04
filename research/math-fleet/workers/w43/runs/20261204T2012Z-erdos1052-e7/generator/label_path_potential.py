"""Finite label-specific path refinements of the frozen mod-1155 potential.

No new primes are assumed: only certified proper divisors or Fermat
compositeness witnesses can remove a branch from the local maximum.
"""
from collections import Counter
import json
from pathlib import Path
from quantized_cutoff_exact import ExactGridModel

BASE = Path(__file__).resolve().parent


class LabelModel(ExactGridModel):
    def __init__(self, *args, label_steps=0, **kwargs):
        super().__init__(*args, **kwargs)
        self.label_steps = label_steps
        assert self.residue_modulus == 1155 and 0 <= label_steps <= 2
        cert = json.loads((BASE/"residue1155_integer_certificate.json").read_text())
        assert cert["multiplier_cutoff"] == 16 and cert["common_denominator"] == 348364800
        self.D = [cert["common_denominator"] * 840**i for i in range(label_steps+1)]
        self.coeff = cert["coefficients"]
        self.label_cache = [{} for _ in range(label_steps+1)]
        self.label_stats = Counter()

    def alpha(self, p, level):
        if level == 0:
            x = self.coeff[p%1155]
            ordinary = self.D[0]//2 if p%3 == 2 else self.D[0]
            return min(ordinary, x) if x else ordinary
        cache = self.label_cache[level]
        if p in cache:
            self.label_stats["hits"] += 1
            return cache[p]
        self.label_stats["misses"] += 1
        d, old_d = self.D[level], self.D[level-1]
        old = self.alpha(p,level-1)*840
        best = d//8  # 2/K for K=16
        for m in range(2,16,2):
            if 2*d <= m*best or old <= best:
                break
            q = m*p-1
            # Even if the previous coarser coefficient at q were exact, this
            # multiplier might not improve the current maximum. Avoid an
            # unnecessary expensive compositeness test in that case.
            upper = (old_d + self.alpha(q,0)*(old_d//self.D[0]))*(840//m)
            if upper <= best:
                continue
            self.label_stats["composite_queries"] += 1
            if self.composite(q):
                self.label_stats["composite_exclusions"] += 1
                continue
            term = (old_d+self.alpha(q,level-1))*(840//m)
            best = max(best,term)
        out = min(old,best)
        self.label_stats["strict_improvements"] += int(out<old)
        cache[p] = out
        return out

    def residue_potential(self,p):
        d = self.D[self.label_steps]
        return d*(p+1), d*p-self.alpha(p,self.label_steps)
