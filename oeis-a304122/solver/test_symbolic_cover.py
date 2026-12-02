import copy
import random
import unittest
from periodic_cover import Form,Predicate,cover
from symbolic_cover import prove_cover,check_tree
from test_periodic_cover import slow_check

class TestSymbolic(unittest.TestCase):
    def test_random_against_independent_oracle(self):
        rng=random.Random(505184); counts={};nodes=0
        for _ in range(1500):
            f=Form(rng.randrange(2,9),rng.randrange(2,9),1,rng.randrange(4),rng.randrange(4))
            ps=[Predicate(rng.randrange(1,15),rng.randrange(-10,15),rng.choice([True,False]))
                for _ in range(rng.randrange(1,7))]
            r=prove_cover(f,ps)
            self.assertNotEqual(r['status'],'budget_exhausted')
            ref=slow_check(f,ps)
            self.assertEqual(r['status']=='covered',ref,(f,ps,r))
            if ref:
                self.assertTrue(check_tree(f,ps,r['tree'])['accepted'])
            else:
                a,b=r['uncovered'];t=f.base_a**a+f.base_b**b
                self.assertFalse(any(((t-p.residue)%p.modulus==0)==p.equal for p in ps))
            counts[r['status']]=counts.get(r['status'],0)+1;nodes+=r['nodes']
        print('symbolic_cases=',counts,'nodes=',nodes)

    def test_huge_period_without_grid(self):
        f=Form(2,3,1,1,1)
        # t always odd, but add irrelevant rules with enormous joint periods.
        ps=[Predicate(2,1)]+[Predicate(p,0) for p in [97,101,103,107,109,113,127,131,137,139]]
        r=prove_cover(f,ps,max_nodes=10)
        self.assertEqual(r['status'],'covered')
        self.assertEqual(r['nodes'],1)
        self.assertGreater(r['joint_periods'][0]*r['joint_periods'][1],50_000_000)
        self.assertTrue(check_tree(f,ps,r['tree'],max_nodes=10)['accepted'])
        print('huge_grid_periods=',r['joint_periods'],'nodes=',r['nodes'])
        with self.assertRaises(ValueError): cover(f,ps,max_cells=50_000_000)

    def test_real_split_and_malformed_tree(self):
        f=Form(2,3,1,0,0)
        ps=[Predicate(2,0),Predicate(2,1)]
        r=prove_cover(f,ps)
        self.assertEqual(r['status'],'covered')
        self.assertTrue(check_tree(f,ps,r['tree'])['accepted'])
        with self.assertRaises(ValueError): check_tree(f,ps,r['tree'][:-1])
        bad=copy.deepcopy(r['tree']);bad[0]=[0,100]
        with self.assertRaises(ValueError): check_tree(f,ps,bad)
        # Nontrivial mixed periodic rule at the root; prove all residues mod3.
        f=Form(2,5,1,0,0);ps=[Predicate(3,i) for i in range(3)]
        r=prove_cover(f,ps)
        self.assertEqual(r['status'],'covered');self.assertGreater(r['depth'],0)
        self.assertTrue(check_tree(f,ps,r['tree'])['accepted'])
        bad=copy.deepcopy(r['tree']);bad[0][3].pop()
        with self.assertRaises(ValueError): check_tree(f,ps,bad)
        self.assertEqual(prove_cover(f,ps,max_nodes=1)['status'],'budget_exhausted')

if __name__=='__main__': unittest.main(verbosity=2)
