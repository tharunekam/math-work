import itertools
import random
import unittest
from math import prod
from cover_search import search,signatures
from periodic_cover import Form,verify_progression
from cover_certificate import combine_congruences
from test_periodic_cover import slow_period


def brute_family(form,ms,ds,sq,allow=None):
    # Independent enumerate all residue assignments and all exponent pairs in
    # the full product-state period, check raw integer congruences directly.
    allmod=ms+tuple(d*d for d in sq)
    ta,pa=slow_period(form.base_a,allmod);tb,pb=slow_period(form.base_b,allmod)
    tset={form.scale*(form.base_a**a+form.base_b**b) for a in range(form.min_a,max(form.min_a,ta)+pa)
          for b in range(form.min_b,max(form.min_b,tb)+pb)
          if not any((form.base_a**a+form.base_b**b)%(d*d)==0 for d in sq)}
    for rs in itertools.product(*(range(m) if allow is None or m not in allow else allow[m] for m in ms)):
        r,M=combine_congruences(zip(rs,ms))
        if all(any((r-t)%d==0 for d in ds) for t in tset) and all((r-d-t)%M!=0 for d in ds for t in tset):
            return True
    return False


class TestSearch(unittest.TestCase):
    def test_synthetic_known_solution(self):
        # Infinite family with p + 2**a + 3**b, a,b >=1.
        result=search(Form(2,3,1,1,1),[2,3],residual_divisors=[2])
        self.assertEqual(result['status'],'solved')
        self.assertEqual((result['residue'],result['modulus']),(5,6))
        self.assertTrue(result['certificate']['accepted'])

    def test_exact_small_families(self):
        rng=random.Random(6721);counts={}
        for _ in range(120):
            f=Form(rng.randrange(2,5),rng.randrange(2,5),rng.randrange(1,4),rng.randrange(2),rng.randrange(2))
            ms=rng.choice([(2,3),(2,5),(2,3,5),(3,4)])
            ds=tuple(m for m in ms if rng.random()<0.75)
            sq=rng.choice([(),(2,),(3,)])
            allow={m:tuple(r for r in range(m) if rng.random()<0.8) for m in ms if rng.random()<0.4}
            result=search(f,ms,residual_divisors=ds,square_divisors=sq,allowed_residues=allow)
            self.assertNotEqual(result['status'],'budget_exhausted')
            self.assertEqual(result['status']=='solved',brute_family(f,ms,ds,sq,allow),(f,ms,ds,sq,allow,result))
            counts[result['status']]=counts.get(result['status'],0)+1
        print('csp_families=',counts)

    def test_budget_and_invalid_cases(self):
        f=Form(2,3,1,1,1)
        self.assertEqual(search(f,[2,3],residual_divisors=[2],max_cells=1)['status'],'budget_exhausted')
        self.assertEqual(search(f,[2,3,7],residual_divisors=[2],max_nodes=1)['status'],'budget_exhausted')
        with self.assertRaises(ValueError): search(f,[2,4],residual_divisors=[2])
        with self.assertRaises(ValueError): search(f,[2,3],residual_divisors=[2],composite_exceptions={2:2})
        self.assertEqual(search(f,[2,3],residual_divisors=[2],allowed_residues={3:[0,1]})['status'],'infeasible_in_family')

if __name__=='__main__': unittest.main(verbosity=2)
