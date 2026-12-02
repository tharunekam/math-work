import itertools
import random
import unittest
from math import gcd,lcm
from periodic_cover import Form,Predicate,scaled_predicate,cover,verify_progression
from cover_certificate import Problem,pairs
from test_cover_certificate import reference_prime,reference_squarefree


def slow_period(base,moduli):
    # Independent full product-state orbit, not individual orbit lcm.
    seen={}; state=tuple(1%m for m in moduli); n=0
    while state not in seen:
        seen[state]=n; n+=1
        state=tuple(v*base%m for v,m in zip(state,moduli))
    return seen[state],n-seen[state]


def slow_check(f,ps):
    ms=tuple(p.modulus for p in ps)
    ta,pa=slow_period(f.base_a,ms);tb,pb=slow_period(f.base_b,ms)
    for a in range(f.min_a,max(f.min_a,ta)+pa):
        for b in range(f.min_b,max(f.min_b,tb)+pb):
            t=f.base_a**a+f.base_b**b
            if not any(((t-p.residue)%p.modulus==0)==p.equal for p in ps):
                return False
    return True


class TestPeriodic(unittest.TestCase):
    def test_scaled_predicates(self):
        for scale,r,m,eq in itertools.product(range(1,13),range(-5,15),range(1,15),(True,False)):
            p=scaled_predicate(scale,r,m,eq)
            for t in range(25):
                self.assertEqual(((scale*t-r)%m==0)==eq,((t-p.residue)%p.modulus==0)==p.equal)

    def test_random_against_product_orbit(self):
        rng=random.Random(1042)
        good=bad=0
        for i in range(2000):
            f=Form(rng.randrange(2,8),rng.randrange(2,8),1,rng.randrange(5),rng.randrange(5))
            ps=[Predicate(rng.randrange(1,13),rng.randrange(-5,13),rng.choice([True,False]))
                for _ in range(rng.randrange(1,5))]
            got=cover(f,ps)
            self.assertEqual(got['covered'],slow_check(f,ps),(f,ps))
            if got['covered']: good+=1
            else:
                bad+=1
                a,b=got['uncovered'];t=f.base_a**a+f.base_b**b
                self.assertGreaterEqual(a,f.min_a);self.assertGreaterEqual(b,f.min_b)
                self.assertFalse(any(((t-p.residue)%p.modulus==0)==p.equal for p in ps))
        print('periodic_cases=',good+bad,'covered=',good,'uncovered=',bad)

    def test_synthetic_infinite_family(self):
        # Toy problem: n=prime+2^a+3^b, a,b>=1. For n=5 mod6, residual p is
        # even, so prime p=2, but n-2 is divisible by 3 and the shift is not.
        f=Form(2,3,1,1,1)
        r=verify_progression(f,5,6,square_divisors=[],residual_divisors=[2],exception_moduli={2:[3]})
        self.assertTrue(r['accepted'])
        for n in range(5,5000,6):
            self.assertFalse(any(reference_squarefree(t) and reference_prime(p)
                             for a,b,t,p in pairs(Problem(n,2,3,1,1,1))))
        # Omitting b>=1 makes the equality exception possible.
        self.assertFalse(verify_progression(Form(2,3,1,1,0),5,6,square_divisors=[],residual_divisors=[2],exception_moduli={2:[3]})['accepted'])
        # Only parity does not exclude p=2.
        self.assertFalse(verify_progression(f,1,2,square_divisors=[],residual_divisors=[2],exception_moduli={2:[2]})['accepted'])

    def test_constant_and_non_coprime(self):
        # Shift squarefree impossible: powers of 4 and 8 with a,b>=1 imply 4|t.
        self.assertTrue(verify_progression(Form(4,8,1,1,1),0,1,square_divisors=[2],residual_divisors=[],exception_moduli={})['accepted'])
        # Explicit composite covering divisor 4, even if p=4.
        f=Form(2,3,4,1,1)
        self.assertTrue(verify_progression(f,0,4,square_divisors=[],residual_divisors=[4],exception_moduli={},composite_exceptions={4:2})['accepted'])
        with self.assertRaises(ValueError): verify_progression(f,0,4,square_divisors=[],residual_divisors=[4],exception_moduli={},composite_exceptions={4:4})
        # gcd not dividing rhs means equation is impossible (and negation tautological).
        self.assertTrue(cover(f,[scaled_predicate(4,1,2,False)])['covered'])
        self.assertFalse(cover(f,[scaled_predicate(4,1,2,True)])['covered'])

    def test_reject_bad_certificates_and_budget(self):
        f=Form(2,3)
        for kwargs in (
            {'residual_divisors':[2],'exception_moduli':{}},
            {'residual_divisors':[2],'exception_moduli':{2:[5]}},
            {'residual_divisors':[5],'exception_moduli':{5:[2]}},
            {'residual_divisors':[2],'exception_moduli':{2:[2],3:[2]}},
        ):
            with self.assertRaises(ValueError): verify_progression(f,1,6,square_divisors=[],**kwargs)
        with self.assertRaises(ValueError): cover(f,[Predicate(101,0)],max_orbit_modulus=100)
        with self.assertRaises(ValueError): cover(f,[Predicate(7,0)],max_cells=1)
        with self.assertRaises(ValueError): cover(f,[Predicate(7,0)],max_bitset_bytes=1)

if __name__=='__main__': unittest.main(verbosity=2)
