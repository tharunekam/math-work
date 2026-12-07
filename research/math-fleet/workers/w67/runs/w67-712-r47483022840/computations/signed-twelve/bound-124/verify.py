"""Regenerate the complete E98/H4 roster, compare the E100/H5 control, and check E130/H5."""
from pathlib import Path
import gzip,hashlib,json,subprocess,tempfile
R=Path(__file__).resolve().parent
def run(cmd,**kw):return subprocess.run(cmd,check=True,capture_output=True,**kw)
def main():
    result={}
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        for name in ('marked','hole-shapes','unique'):
            run(['c++','-O3','-mpopcnt','-std=c++17',R/(name+'.cpp'),'-o',d/name])
        def db(name):
            b=(R/name).read_bytes()
            return gzip.decompress(b) if name.endswith('.gz') else b
        def marked(n,h,e,H,data,key,log):
            q=run([d/'marked',str(n),str(h),str(e),str(H)],input=data)
            assert q.stderr==db(log)
            result[key]=[q.stderr.decode().splitlines(),q.stdout.count(b'\n'),hashlib.sha256(q.stdout).hexdigest()]
            return q.stdout
        control=marked(10,4,100,5,db('E74-H4.txt.gz'),'control100','control100.log')
        norm=run([d/'unique','11'],input=control).stdout
        assert norm.count(b'\n')==67
        union=run([d/'unique','11'],input=norm+db('E100-H5.txt'))
        assert union.stderr==db('control100-union.log')
        low=marked(10,3,98,4,db('E72-H3.txt.gz'),'parent72','E98-low.log')
        high=marked(10,4,98,4,db('high10-H4.txt.gz'),'parents73and74','E98-high.log')
        old=run([d/'unique','11'],input=low+high)
        assert old.stderr==db('E98-unique.log') and old.stdout==db('E98-H4.txt')
        result['E98-roster-sha256']=hashlib.sha256(old.stdout).hexdigest()
        shapes=run([d/'hole-shapes','11','4'],input=old.stdout)
        assert shapes.stdout==db('E98-shapes.tsv')
        result['E98-shapes']=shapes.stdout.decode().splitlines()
        assert not marked(11,4,130,5,old.stdout,'optional-E98-to130','E130-low.log')
        assert not marked(11,5,130,5,db('E100-H5.txt'),'E100-to130','E130-high100.log')
        q=run(['node',R/'shape-cut.cjs'])
        assert q.stdout==db('shape-cut.json')
        result['shape-projection']=json.loads(q.stdout)
        print(json.dumps(result,indent=2))
if __name__=='__main__':main()
