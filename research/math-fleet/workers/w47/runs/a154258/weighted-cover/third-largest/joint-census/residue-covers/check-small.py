from itertools import product
from pathlib import Path
import hashlib,json,random,struct,subprocess,tempfile
root=Path(__file__).resolve().parent
rng=random.Random(329771)
with tempfile.TemporaryDirectory() as temp:
    temp=Path(temp)
    def compile_source(name,relax=False):
        text=(root/(name+'.cpp')).read_text()
        if relax:
            text=text.replace('if(n!=24576||k!=108)','if(n<3||n>100||k<2||k>8)')
        src=temp/(name+'.cpp');src.write_text(text)
        exe=temp/name;subprocess.run(['c++','-O3','-std=c++17',str(src),'-o',str(exe)],check=True)
        return exe
    basic=compile_source('domain-check');weighted=compile_source('weighted-proof',True)
    overall=[0,0]; branches=[0,0]; tested=0
    for case in range(150):
        n=rng.randrange(6,23); k=rng.randrange(2,7); widths=[3]+[rng.randrange(2,5) for j in range(1,k)]
        cols=[[rng.randrange(w) for _ in range(n)] for w in widths]
        masks=[[sum(1<<i for i,x in enumerate(column) if x==v) for v in range(w)] for w,column in zip(widths,cols)]
        target=(1<<n)-1;present=set()
        for choices in product(*[range(w) for w in widths]):
            hit=0
            for j,x in enumerate(choices):hit|=masks[j][x]
            if hit==target:present.add(choices[0])
        stream=struct.pack('<II',n,k)+b''.join(struct.pack('<I',w)+struct.pack('<'+'H'*n,*column) for w,column in zip(widths,cols))
        mat=temp/'mat.pack';mat.write_bytes(stream)
        decision=json.loads(subprocess.check_output([str(basic),str(mat)]))['feasible']
        assert decision==bool(present),(case,decision,present)
        overall[int(decision)]+=1
        for x in range(3):
            log=temp/f'{case}-{x}.log';result=json.loads(subprocess.check_output([str(weighted),str(mat),str(x),str(log)]))
            assert result['uncoverable']==(x not in present),(case,x,result,present)
            branches[int(x in present)]+=1
        tested+=1
    print(json.dumps({'seed':329771,'matrices':tested,'globalInfeasible':overall[0],'globalFeasible':overall[1],
                      'fixedBranchesInfeasible':branches[0],'fixedBranchesFeasible':branches[1],
                      'identity':'Exact exhaustive enumeration of every joint choice agrees with both checkers.'}))

