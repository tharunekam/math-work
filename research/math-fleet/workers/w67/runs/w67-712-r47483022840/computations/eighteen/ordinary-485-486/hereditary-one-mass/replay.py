from hashlib import sha1,sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sys,json
root=Path(__file__).resolve().parent
first,second,output=map(lambda s:Path(s).resolve(),sys.argv[1:4])
def blob(p):
    v=p.read_bytes();return sha1(b'blob '+str(len(v)).encode()+b'\0'+v).hexdigest()
assert sha256(first.read_bytes()).hexdigest()=='b7c3b749cfc9122f0dce5d07bb1e743afb64feb496b299a3ffeee21a0462d970'
assert sha256(second.read_bytes()).hexdigest()=='7f343f5af2967787eb5a82d499597f5e7e617d7591147d4a6a42044a81b8fdc8'
source=root/'links.cpp'
with TemporaryDirectory()as td:
    exe=Path(td)/'links';build=['g++','-pipe','-O2','-std=c++20',str(source),'-o',str(exe)]
    c=subprocess.run(build,capture_output=True,text=True);assert c.returncode==0,(c.stdout,c.stderr)
    cmd=list(map(str,[exe,first,second]));p=subprocess.run(cmd,capture_output=True,text=True)
    assert p.returncode==0 and not p.stderr,(p.stdout,p.stderr)
rows=[list(map(int,s.split()))for s in p.stdout.splitlines()]
assert len(rows)==2 and rows[0][:6]==[485,823,14814,80,82,12] and rows[1][:5]==[486,16,288,81,81] and rows[1][5]<=12
cases=[]
for r in range(18):
    k=max(1,80-12*(17-r),(r*(r-1)+27)//28 if r>=8 else 0)
    a=5;b=95-9*r;c0=176-27*r+18*k;d=302-54*r+81*k
    def order_coefficients(h):
        A,B,C,D=a*h**3,b*h*h,c0*h,d
        return [A,D,A+B,D+C,A+2*B+C,D+2*C+B,A+3*B+3*C+D]
    h=next(n for n in range(1,20) if min(order_coefficients(n))>=0)
    cases.append(dict(outdegree=r,minimum_omitted_link_edges=k,scale=h,t_cubic=[a,3*b,3*c0,d],order_coefficients=order_coefficients(h)))
result=dict(ordinary_parent_models=839,roster_git_blobs=[blob(first),blob(second)],source_git_blob=blob(source),build_command=build,build_stdout=c.stdout,build_stderr=c.stderr,build_exit_status=c.returncode,command=cmd,stdout=p.stdout,stderr=p.stderr,exit_status=p.returncode,catalogue_columns=['edges','models','centres','smallest_degree','largest_degree','largest_codegree','maximal_independent_rows','maximal_7_sets','tested_7set_extensions','arc_search_nodes'],cases=cases,two_weight_E485_receipt='d4b91b3ae9671e370a95861defe6b2566fa341a2',two_weight_E486_receipt='eb617353604c5ca0a48169ad82073dc22bb4efb4')
output.write_text(json.dumps(result,indent=2)+'\n')
print(blob(output),rows,flush=True)
