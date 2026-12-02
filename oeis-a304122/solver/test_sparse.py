import unittest, copy
from lazy_search import synthesize
from periodic_cover import Form
from sparse_cover import construct,verify_finite
from symbolic_cover import BudgetExceeded

class Tests(unittest.TestCase):
    def config(self, a,b,c=1,amin=1,bmin=1):
        return {'format':'exponential-prime-cover-v1','form':{'base_a':a,'base_b':b,'scale':c,'min_a':amin,'min_b':bmin},'moduli':[2],'residual_divisors':[2],'square_divisors':[],'composite_exceptions':{},'allowed_residues':{'2':[1]}}
    def test_sparse(self):
        # Odd + even base, positive exponents: t odd. Odd n forces p=2,
        # and actual representations exist in this progression.
        for a,b in [(2,3),(4,3),(6,5),(8,7),(10,9)]:
            config=self.config(a,b)
            form=Form(**config['form'])
            r=synthesize(form,[2],residual_divisors=[2],allowed_residues={2:[1]},primary_only=True)
            self.assertEqual(r['status'],'primary_covered')
            old=synthesize(form,[2],residual_divisors=[2],allowed_residues={2:[1]})
            self.assertEqual(old['status'],'infeasible_in_family')
            for low in [7,100,1000,10000]:
                packet=construct(config,r,lower=low)
                ans=verify_finite(packet)
                self.assertTrue(ans['accepted'])
                self.assertEqual(ans['n']%2,1)
                n=ans['n']; self.assertGreaterEqual(n,low)
                self.assertTrue(all(2+a**i+b**j!=n for i in range(1,n.bit_length()) for j in range(1,n.bit_length())))
                self.assertGreater(packet['block']['length'],packet['block']['bound'])
    def test_reject(self):
        c=self.config(2,3);r=synthesize(Form(2,3,1,1,1),[2],residual_divisors=[2],allowed_residues={2:[1]},primary_only=True)
        p=construct(c,r,lower=7)
        self.assertEqual(p['n'],11)
        self.assertGreater(len(p['finite']['witnesses']),0)
        q=copy.deepcopy(p);q['finite']['witnesses'].pop()
        with self.assertRaises(ValueError): verify_finite(q)
        q=copy.deepcopy(r);q['residue']=0
        with self.assertRaises(ValueError): construct(c,q,lower=7)
        with self.assertRaises(BudgetExceeded): construct(c,r,lower=100000,max_pairs=1)
    def test_old_verifier_does_not_accept_primary(self):
        from certificate_cli import verify_packet
        c=self.config(2,3);r=synthesize(Form(2,3,1,1,1),[2],residual_divisors=[2],allowed_residues={2:[1]},primary_only=True)
        with self.assertRaises(ValueError): verify_packet({'config':c,'result':r})
if __name__=='__main__': unittest.main()
