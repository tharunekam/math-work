import random
import unittest
from periodic_cover import Form,verify_progression
from lazy_search import synthesize
from test_cover_search import brute_family

class TestLazySearch(unittest.TestCase):
    def test_small_exact_families(self):
        rng=random.Random(122334);counts={};rounds=0
        for _ in range(160):
            f=Form(rng.randrange(2,5),rng.randrange(2,5),rng.randrange(1,4),rng.randrange(2),rng.randrange(2))
            ms=rng.choice([(2,3),(2,5),(2,3,5),(3,4)])
            ds=tuple(m for m in ms if rng.random()<0.75);sq=rng.choice([(),(2,),(3,)])
            allow={m:tuple(r for r in range(m) if rng.random()<0.8) for m in ms if rng.random()<0.4}
            result=synthesize(f,ms,residual_divisors=ds,square_divisors=sq,allowed_residues=allow)
            self.assertNotEqual(result['status'],'budget_exhausted')
            self.assertEqual(result['status']=='solved',brute_family(f,ms,ds,sq,allow),(f,ms,ds,sq,allow,result))
            if result['status']=='solved':
                self.assertTrue(verify_progression(f,result['residue'],result['modulus'],square_divisors=sq,
                  residual_divisors=ds,exception_moduli={d:list(ms) for d in ds})['accepted'])
            counts[result['status']]=counts.get(result['status'],0)+1;rounds+=result.get('rounds',0)
        print('lazy_families=',counts,'rounds=',rounds)

    def test_resume_and_invalid_checkpoint(self):
        f=Form(2,3,1,1,1)
        r=synthesize(f,[2,3],residual_divisors=[2],max_rounds=1)
        self.assertEqual(r['status'],'budget_exhausted');self.assertTrue(r['checkpoint'])
        next_r=synthesize(f,[2,3],residual_divisors=[2],checkpoint=r['checkpoint'])
        self.assertEqual(next_r['status'],'solved');self.assertEqual(next_r['residue'],5)
        with self.assertRaises(ValueError): synthesize(f,[2,3],residual_divisors=[2],checkpoint=[{'kind':'primary','a':0,'b':1}])
        with self.assertRaises(ValueError): synthesize(f,[2,3],residual_divisors=[2],checkpoint=[{'kind':'exception','a':1,'b':1,'d':3}])

    def test_large_grid_synthesis(self):
        # This is a generic synthetic stress test, not a target-specific run.
        f=Form(2,3,1,1,1);ms=[2,3,97,101,103,107,109,113,127,131,137,139]
        r=synthesize(f,ms,residual_divisors=[2],allowed_residues={3:[2]},max_cover_nodes=100)
        self.assertEqual(r['status'],'solved');self.assertEqual(r['residue']%6,5)
        self.assertGreater(r['modulus'],10**18)
        print('huge_progression_modulus=',r['modulus'],'oracle_nodes=',r['oracle_nodes'],'rounds=',r['rounds'])

if __name__=='__main__': unittest.main(verbosity=2)
