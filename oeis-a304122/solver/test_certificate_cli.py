import copy
import json
import unittest
from certificate_cli import verify_packet,parse_config,FORMAT
from lazy_search import synthesize
from periodic_cover import Form

class TestPacket(unittest.TestCase):
    def packet(self):
        c={'format':FORMAT,'form':{'base_a':2,'base_b':3,'scale':1,'min_a':1,'min_b':1},
           'moduli':[2,3,7],'residual_divisors':[2],'square_divisors':[],
           'composite_exceptions':{},'allowed_residues':{'3':[2]}}
        r=synthesize(Form(**c['form']),c['moduli'],residual_divisors=[2],allowed_residues={3:[2]})
        self.assertEqual(r['status'],'solved')
        return json.loads(json.dumps({'config':c,'result':r}))
    def test_packet_roundtrip(self):
        p=self.packet();r=verify_packet(p)
        self.assertTrue(r['accepted']);self.assertEqual(r['residue']%6,5)
        for edit in ('modulus','residue','trees','exceptions','rule','config'):
            bad=copy.deepcopy(p)
            if edit=='modulus': bad['result']['modulus']+=1
            elif edit=='residue': bad['result']['residue']+=1
            elif edit=='trees': bad['result']['trees']['primary']=[]
            elif edit=='exceptions': bad['result']['trees']['exceptions']={}
            elif edit=='rule': bad['result']['trees']['primary'][0]=[0,999]
            elif edit=='config': bad['config']['form']['min_b']=0
            with self.assertRaises(ValueError,msg=edit): verify_packet(bad)
    def test_non_solution_rejected(self):
        p=self.packet();p['result']['status']='budget_exhausted'
        with self.assertRaises(ValueError): verify_packet(p)

if __name__=='__main__': unittest.main(verbosity=2)
