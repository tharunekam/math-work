import itertools
import math
import random
import unittest
from dataclasses import asdict
from cover_certificate import (Problem,Witness,pairs,powers_upto,good_witness,
    propose,verify,merge_congruences,combine_congruences,power_orbit)


def reference_pairs(q):
    # Deliberately independent enumeration by a conservative exponent bound.
    # For bases >=2, e <= n suffices, but using bit_length+1 saves time.
    bound = max(q.n.bit_length()+1, 1)
    return [(a,b,q.base_a**a+q.base_b**b,q.n-q.scale*(q.base_a**a+q.base_b**b))
            for a in range(q.min_a,bound) for b in range(q.min_b,bound)
            if q.n-q.scale*(q.base_a**a+q.base_b**b)>=2]


def reference_prime(n):
    return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))


def reference_squarefree(n):
    return n>=1 and all(n%(d*d) for d in range(2,math.isqrt(n)+1))


class TestCertificate(unittest.TestCase):
    def test_enumeration_exhaustive(self):
        # 24,300 configurations; deliberately excludes the prize problem's bases.
        checked=0
        for n,A,B,k,a,b in itertools.product(range(100),[2,3,4],[3,4,6],[1,2,3],range(3),range(3)):
            q=Problem(n,A,B,k,a,b)
            self.assertEqual(list(pairs(q)),reference_pairs(q),q)
            checked+=1
        self.assertEqual(checked,24300)

    def test_certificates_exhaustive(self):
        checked=accepted=rejected=0
        for n,A,B,k,a,b in itertools.product(range(0,151),[2,3],[3,4],[1,2],range(2),range(2)):
            q=Problem(n,A,B,k,a,b)
            # For this tiny domain trial division through sqrt(n) is complete.
            ds=range(2,math.isqrt(n)+1)
            cert,uncovered=propose(q,ds,ds)
            ref=[(a,b,t,p) for a,b,t,p in reference_pairs(q)
                 if reference_squarefree(t) and reference_prime(p)]
            self.assertEqual(uncovered,ref,q)
            if not ref:
                counts=verify(q,cert)
                self.assertEqual(counts['pairs'],len(reference_pairs(q)))
                accepted+=1
            else:
                with self.assertRaises(ValueError): verify(q,cert)
                rejected+=1
            checked+=1
        self.assertEqual(checked,4832)
        self.assertGreater(accepted,0)
        self.assertGreater(rejected,0)
        print('certificate_cases=',checked,'accepted=',accepted,'rejected=',rejected)

    def test_prime_equality(self):
        self.assertFalse(good_witness(7,3,'composite',3))
        self.assertFalse(good_witness(7,2,'composite',2))
        self.assertTrue(good_witness(7,9,'composite',3))
        self.assertTrue(good_witness(36,7,'square',6))
        q=Problem(7,2,3,1,1,1)
        self.assertEqual(list(pairs(q)),[(1,1,5,2)])
        with self.assertRaises(ValueError): verify(q,[Witness(1,1,'composite',2)])

    def test_missing_duplicates_extra_order(self):
        q=Problem(39,2,3,1,1,1)
        # Find a non-vacuous generic counterexample, not a target search.
        for n in range(30,101):
            p=Problem(n,2,3,1,1,1)
            w,u=propose(p,range(2,101),range(2,101))
            if not u and len(w)>=2:
                q,cert=p,w
                break
        else: self.fail('missing synthetic test case')
        verify(q,cert)
        for altered in (cert[:-1],cert[1:],cert+[cert[-1]],[cert[0]]+cert,
                        [cert[1],cert[0]]+cert[2:]):
            with self.assertRaises(ValueError): verify(q,altered)
        # Changing n grows the admissible exponent domain; the earlier
        # certificate cannot simply be reused even if it covers an old prefix.
        with self.assertRaises(ValueError): verify(Problem(q.n+1000,2,3,1,1,1),cert)

    def test_power_orbits(self):
        for A,m in itertools.product(range(2,30),range(1,80)):
            pre,cyc=power_orbit(A,m)
            self.assertTrue(cyc)
            self.assertEqual(len(set(pre+cyc)),len(pre)+len(cyc))
            for e in range(2*m+10):
                v=pre[e] if e<len(pre) else cyc[(e-len(pre))%len(cyc)]
                self.assertEqual(v,pow(A,e,m),(A,m,e))

    def test_crt_against_brute_force(self):
        for m,k in itertools.product(range(1,17),repeat=2):
            M=math.lcm(m,k)
            for r,s in itertools.product(range(m),range(k)):
                ref=[i for i in range(M) if i%m==r and i%k==s]
                if ref:
                    self.assertEqual(merge_congruences(r,m,s,k),(ref[0],M))
                else:
                    with self.assertRaises(ValueError): merge_congruences(r,m,s,k)
        self.assertEqual(combine_congruences([(2,3),(3,5),(2,7)]),(23,105))

    def test_large_exponent_bounds(self):
        self.assertEqual(list(powers_upto(2,10**100,10)),[])
        self.assertEqual(list(powers_upto(2,0,8)),[(0,1),(1,2),(2,4),(3,8)])
        self.assertEqual(list(powers_upto(3,1,8)),[(1,3)])
        q=Problem(2**1024,2,3,1,1020,0)
        ps=list(pairs(q))
        self.assertTrue(ps)
        self.assertTrue(all(t+p==q.n and p>=2 for _,_,t,p in ps))

    def test_reject_invalid_input(self):
        for kwargs in ({'n':True},{'n':10,'base_a':1},{'n':-1},
                       {'n':10,'min_a':-1},{'n':10,'scale':0}):
            inp=dict(n=10,base_a=2,base_b=3); inp.update(kwargs)
            with self.assertRaises(ValueError): Problem(**inp)
        for kind,d in [('bad',3),('square',1),('composite',True)]:
            with self.assertRaises(ValueError): Witness(0,0,kind,d)

if __name__=='__main__':
    unittest.main(verbosity=2)
