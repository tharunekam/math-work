import random,unittest,copy
from segmented_cover import progression_mask,search,verify_packet
from bounded_cover import search as crt_search
from test_bounded import config,brute
from periodic_cover import Form

class SegmentedTests(unittest.TestCase):
    def test_masks(self):
        rng=random.Random(8142)
        for _ in range(10000):
            n0=rng.randrange(100);step=rng.randrange(1,40);count=rng.randrange(80)
            m=rng.randrange(1,60);r=rng.randrange(m);low=rng.choice([None,rng.randrange(200)])
            truth=sum(1<<j for j in range(count) if (n0+j*step)%m==r and (low is None or n0+j*step>=low))
            self.assertEqual(progression_mask(n0,step,count,m,r,low),truth)
        self.assertEqual(progression_mask(0,1,20,10**100,5),1<<5)
    def test_family_and_progression(self):
        rng=random.Random(921120)
        for i in range(1600):
            f=Form(rng.choice([2,3,4,6,7]),rng.choice([2,3,4,6,7]),rng.choice([1,2,3]),rng.randrange(3),rng.randrange(3))
            ms=rng.choice([(2,3,5),(4,3,7),(2,5,9),(3,7),(4,9),(2,),()])
            ds=tuple(m for m in ms if rng.randrange(2));sq=rng.choice([(),(2,),(2,3),(3,4)])
            allow={m:tuple(r for r in range(m) if rng.randrange(3)) for m in ms if rng.randrange(2)}
            low=rng.randrange(0,150);high=low+rng.randrange(0,60)
            c=config(f,ms,ds,sq,allow);step=rng.randrange(1,13);res=rng.randrange(step)
            expected=brute(c,low,high);filtered=[n for n in expected if n%step==res]
            r=search(c,low,high,progression_modulus=step,progression_residue=res,sparse_threshold=rng.choice([0,1,8,100]))
            self.assertEqual(r['status']=='finite_certificate',bool(filtered),(c,low,high,r))
            if filtered:
                self.assertEqual(r['n'],filtered[0]);self.assertEqual(r['surviving_candidates'],len(filtered));verify_packet(c,r)
            # Independent CRT method, unrestricted progression.
            crt=crt_search(c,low,high);seg=search(c,low,high)
            self.assertEqual(crt['status'],seg['status'])
            if expected:self.assertEqual(seg['n'],expected[0])
    def test_boundaries(self):
        c=config(Form(2,3,1,1,1),[2],[2],(),{2:[1]})
        self.assertEqual(search(c,7,7)['status'],'infeasible_in_window_and_family')
        r=search(c,11,11);self.assertEqual(r['n'],11);verify_packet(c,r)
        for k in ('max_candidates','max_pairs','max_mask_work'):
            self.assertEqual(search(c,7,100,**{k:1})['status'],'budget_exhausted')
        bad=copy.deepcopy(r);bad['progression_modulus']=2;bad['progression_residue']=0
        with self.assertRaises(ValueError):verify_packet(c,bad)
    def test_large_values_and_non_coprime_progression(self):
        c=config(Form(2,3,1,1,1),[2],[2],(),{2:[1]})
        r=search(c,10**50,10**50+10**40,progression_modulus=10**39,progression_residue=1)
        self.assertEqual(r['status'],'finite_certificate');verify_packet(c,r)
        self.assertEqual(r['candidate_slots'],10)
        self.assertEqual(r['surviving_candidates'],10)

if __name__=='__main__':unittest.main()
