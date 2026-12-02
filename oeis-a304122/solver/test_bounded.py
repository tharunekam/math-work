import copy,itertools,random,unittest
from dataclasses import asdict
from bounded_cover import search,verify_result
from periodic_cover import Form
from lazy_search import synthesize
from cover_certificate import Problem,propose


def config(form,ms,ds,sq=(),allow=None):
    return {'format':'exponential-prime-cover-v1','form':asdict(form),'moduli':list(ms),
            'residual_divisors':list(ds),'square_divisors':list(sq),'composite_exceptions':{},
            'allowed_residues':{str(k):list(v) for k,v in (allow or {}).items()}}


def brute(c,lower,upper):
    # Independent direct integer enumeration; no CRT, bitsets, or search helper.
    f=Form(**c['form']);ds=c['residual_divisors'];sq=c['square_divisors'];allow=c['allowed_residues']
    out=[]
    for n in range(lower,upper+1):
        if any(n%int(m) not in rs for m,rs in allow.items()): continue
        ok=True
        for a in range(f.min_a,n.bit_length()):
            for b in range(f.min_b,n.bit_length()):
                t=f.base_a**a+f.base_b**b;p=n-f.scale*t
                if p>=2 and not any(t%(q*q)==0 for q in sq) and not any(1<d<p and p%d==0 for d in ds):
                    ok=False;break
            if not ok: break
        if ok: out.append(n)
    return out


class Tests(unittest.TestCase):
    def test_exhaustive_reference(self):
        rng=random.Random(36712)
        for i in range(600):
            f=Form(rng.choice([2,3,4,6,7]),rng.choice([2,3,4,6,7]),rng.choice([1,2,3]),rng.randrange(3),rng.randrange(3))
            ms=rng.choice([(2,3,5),(4,3,7),(2,5,9),(3,7),(4,9),(2,),()])
            ds=tuple(m for m in ms if rng.randrange(2));sq=rng.choice([(),(2,),(2,3),(3,4)])
            allow={m:tuple(r for r in range(m) if rng.randrange(3)) for m in ms if rng.randrange(2)}
            low=rng.randrange(0,100);high=low+rng.randrange(0,40)
            c=config(f,ms,ds,sq,allow);expected=brute(c,low,high);r=search(c,low,high)
            baseline=search(c,low,high,optimized=False)
            self.assertEqual(r['status'],baseline['status'])
            if expected:
                self.assertEqual(r['status'],'finite_certificate',(c,low,high,r))
                self.assertIn(r['n'],expected)
                self.assertTrue(verify_result(c,r)['accepted'])
            else:
                self.assertEqual(r['status'],'infeasible_in_window_and_family',(c,low,high,r))
    def test_prime_equality(self):
        f=Form(2,3,1,1,1);c=config(f,[2],[2],(),{2:[1]})
        self.assertEqual(search(c,7,7)['status'],'infeasible_in_window_and_family')
        self.assertEqual(search(c,11,11)['status'],'finite_certificate')
        r=search(c,7,11);self.assertEqual(r['n'],11);self.assertGreater(r['excluded_equalities'],0)
    def test_composite_equality(self):
        f=Form(2,3,1,1,1);c=config(f,[4,3],[4,3])
        # Check composite covering divisors without assuming equality is prime.
        for low in range(7,35):
            r=search(c,low,low);expected=brute(c,low,low)
            self.assertEqual(r['status']=='finite_certificate',bool(expected))
    def test_budgets_and_rejection(self):
        c=config(Form(2,3,1,1,1),[2],[2],(),{2:[1]})
        self.assertEqual(search(c,7,100,max_nodes=1,optimized=False)['status'],'budget_exhausted')
        d=config(Form(2,3,1,1,1),[2,3],[2,3],(),{2:[1]})
        self.assertEqual(search(d,7,100,max_option_work=1)['status'],'budget_exhausted')
        self.assertEqual(search(d,7,100,max_residues=1)['status'],'budget_exhausted')
        self.assertEqual(search(c,7,100,max_mask_bytes=1)['status'],'budget_exhausted')
        self.assertEqual(search(c,7,100,max_pairs=1)['status'],'budget_exhausted')
        self.assertEqual(search(c,7,100,max_equalities=1)['status'],'budget_exhausted')
        r=search(c,11,11);self.assertTrue(verify_result(c,r)['accepted'])
        z=copy.deepcopy(r);z['finite']['witnesses'].pop()
        with self.assertRaises(ValueError):verify_result(c,z)
        z=copy.deepcopy(r);z['n']=13
        with self.assertRaises(ValueError):verify_result(c,z)
        with self.assertRaises(ValueError):verify_result(c,search(c,7,7))
    def test_strictly_weaker_than_infinite_cover(self):
        c=config(Form(2,3,1,0,0),[2,5,11],[2,5,11],[2,3],{2:[1]})
        r=search(c,50,350)
        self.assertEqual(r['status'],'finite_certificate')
        self.assertIn(r['n'],brute(c,50,350))
        # Four shifts cannot all be covered with the available divisors:
        # no square obstruction; 2 cannot cover odd residuals; 5 covers at
        # most 2 shifts and 11 at most 1. This is an independent witness of
        # impossibility of a universal primary covering in this family.
        ss=[1+3**b for b in (0,2,4,6)]
        self.assertTrue(all(s%4 and s%9 and s%2==0 for s in ss))
        self.assertEqual(max(sum(s%5==r for s in ss) for r in range(5)),2)
        self.assertEqual(len({s%11 for s in ss}),4)
        # An explicit concrete certificate for 197 is available nonetheless.
        e=search(c,197,197)
        self.assertEqual(e['verified_counts'],{'pairs':39,'square':3,'composite':36})
        self.assertTrue(verify_result(c,e)['accepted'])
    def test_huge_window(self):
        c=config(Form(2,3,1,1,1),[2],[2],(),{2:[1]})
        r=search(c,10**40,10**40+10**20)
        self.assertEqual(r['status'],'finite_certificate')
        self.assertTrue(verify_result(c,r)['accepted'])
        self.assertLess(r['nodes'],4)

if __name__=='__main__':unittest.main()
