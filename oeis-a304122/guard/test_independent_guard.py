import copy
import unittest
import math
from independent_guard import verify,load,log_floor,unique_object

class GuardTests(unittest.TestCase):
    def setUp(self):
        self.p=load('synthetic-segmented-packet.json')
        self.form=(2,3,1,0,0)
    def check(self,p=None,form=None,**kw):
        opts={'low':197,'high':197,'modulus':2,'residue':1};opts.update(kw)
        return verify(self.p if p is None else p,self.form if form is None else form,**opts)
    def test_positive(self):
        self.assertEqual(self.check()['pairs'],39)
    def test_order_independent(self):
        self.p['result']['finite']['witnesses'].reverse()
        self.assertEqual(self.check()['pairs'],39)
    def test_wrong_form(self):
        with self.assertRaises(ValueError):self.check(form=(2,5,2,1,0))
    def test_wrong_domain(self):
        for opts in ({'low':198,'high':200},{'residue':0},{'low':1,'high':196}):
            with self.assertRaises(ValueError):self.check(**opts)
    def test_missing_pairs(self):
        for i in range(39):
            q=copy.deepcopy(self.p);q['result']['finite']['witnesses'].pop(i)
            with self.assertRaises(ValueError):self.check(q)
    def test_duplicate_pairs(self):
        for i in range(39):
            q=copy.deepcopy(self.p);q['result']['finite']['witnesses'].append(q['result']['finite']['witnesses'][i])
            with self.assertRaises(ValueError):self.check(q)
    def test_equal_divisor(self):
        for i,w in enumerate(self.p['result']['finite']['witnesses']):
            if w['kind']=='composite':
                q=copy.deepcopy(self.p)
                q['result']['finite']['witnesses'][i]['d']=197-(2**w['a']+3**w['b'])
                with self.assertRaises(ValueError):self.check(q)
    def test_tampered_form(self):
        for part in (self.p['config']['form'],self.p['result']['finite']['problem']):
            for k,v in list(part.items()):
                part[k]=v+1
                with self.assertRaises(ValueError):self.check()
                part[k]=v
    def test_extra_nonadmissible(self):
        self.p['result']['finite']['witnesses'].append({'a':7,'b':4,'kind':'square','d':2})
        with self.assertRaises(ValueError):self.check()
    def test_strict_integer(self):
        self.p['result']['finite']['witnesses'][0]['a']=False
        with self.assertRaises(ValueError):self.check()
    def test_duplicate_json(self):
        with self.assertRaises(ValueError):unique_object([('a',1),('a',1)])
    def test_budget(self):
        with self.assertRaises(ValueError):self.check(max_pairs=39)
    def test_exact_exponent_bounds(self):
        for base in range(2,21):
            for k in range(1,60):
                p=base**k
                self.assertEqual(log_floor(base,p-1),k-1)
                self.assertEqual(log_floor(base,p),k)
                self.assertEqual(log_floor(base,p+1),k)
    def test_small_synthetic_exhaustion(self):
        # Complete enumeration with straightforward trial division; excludes
        # the prize form and never explores a new target.
        checked=0
        for A,B,c,a0,b0 in [(2,3,1,0,0),(3,4,2,1,1),(4,6,3,0,1)]:
            form=(A,B,c,a0,b0)
            formdict=dict(zip(('base_a','base_b','scale','min_a','min_b'),form))
            for n in range(0,301):
                witnesses=[];complete=True
                for a in range(a0,12):
                    for b in range(b0,12):
                        t=A**a+B**b;p=n-c*t
                        if p<2:continue
                        ds=next((d for d in range(2,math.isqrt(t)+1) if t%(d*d)==0),None)
                        dp=next((d for d in range(2,math.isqrt(p)+1) if p%d==0),None)
                        if ds is not None:witnesses.append({'a':a,'b':b,'kind':'square','d':ds})
                        elif dp is not None:witnesses.append({'a':a,'b':b,'kind':'composite','d':dp})
                        else:complete=False
                packet={'config':{'form':formdict},'result':{'status':'finite_certificate','n':n,'finite':{'problem':dict(formdict,n=n),'witnesses':witnesses}}}
                if complete:self.assertEqual(verify(packet,form,n,n)['pairs'],len(witnesses))
                else:
                    with self.assertRaises(ValueError):verify(packet,form,n,n)
                checked+=1
        self.assertEqual(checked,903)

if __name__=='__main__':unittest.main()
