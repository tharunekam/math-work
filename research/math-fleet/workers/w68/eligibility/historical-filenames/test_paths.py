import hashlib
import unittest
from inspect_reductions import ROOTS, inspect

def entry(name, oid=b"x"*20):
    return b"100644 "+name+b"\0"+oid

def read(raw):
    oid=hashlib.sha1(b"tree "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    return inspect(oid,raw)

class TreeCases(unittest.TestCase):
    def test_exact_numbers_and_neighbours(self):
        n=ROOTS[0].encode()
        names=[n+b'.R01.lean', n+b'.R09.lean', n+b'.R1.lean', n+b'.R99.lean',
               n+b'.R00.lean', n+b'.R0.lean', n+b'.R100.lean', n+b'i.R01.lean',
               n+b'.R1.H1.R1.lean', b'other.R05.lean']
        rec=read(b''.join(entry(f) for f in names))
        self.assertEqual([x[0] for x in rec['matches']],[f.decode() for f in names[:4]])
        self.assertEqual([x[0] for x in rec['padded']],[names[i].decode() for i in (0,1,7,9)])

    def test_padded_text_inside_object_sha(self):
        self.assertEqual(read(entry(b'notLean',b'.R04.lean\0'+b'x'*10))['padded'],[])

    def test_wrong_hash(self):
        with self.assertRaises(ValueError):inspect('0'*40,entry(b'notLean'))

if __name__=='__main__':unittest.main()
