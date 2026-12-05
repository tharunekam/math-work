"""Add only failed-literal unit propagation to the source-bound sparse original RUP solver."""
from pathlib import Path
import json, subprocess,sys
here=Path(__file__).resolve().parent
root=next(p for p in here.parents if (p/'input/inputs/formula.cnf').is_file())
t=Path('/dev/shm/w117-region181-failed-literals');t.mkdir(exist_ok=True)
base=(here.parent/'source_solver.cpp').read_text()
body=r'''
    void failedLiterals(const std::string& file) {
        std::ifstream in(file);std::vector<std::pair<int,Row>> goals;std::string line;
        while(std::getline(in,line)){std::istringstream f(line);int id;f>>id;goals.emplace_back(id,part(f));}
        for(int stage=0;stage<5;stage++){
            int before=added,probes=0;
            for(auto &[id,g]:goals){
                auto s=propagate(g);if(s.conflict>=0)continue;
                for(int v=1;v<=278&&s.conflict<0;v++)if(!s.value[v]){
                    for(auto x:{v,-v}){
                        g.push_back(x);auto p=propagate(g);g.pop_back();probes++;
                        if(!learn(p))continue;
                        s=propagate(g);assert(s.conflict>=0||s.eval(-x)>0);
                        if(s.conflict>=0)learn(s);
                        break;
                    }
                }
            }
            output.flush();std::cout<<stage<<" "<<probes<<" "<<added-before<<" "<<added<<std::endl;
            if(added==before)break;
        }
    }
'''
base=base.replace('    void process(const',body+'    void process(const',1).replace('    if(argc>=6&&',r'''    if(argc==6&&std::string(argv[1])=="--failed"){
        Original solver(argv[2],"/dev/null",argv[4]);solver.failedLiterals(argv[3]);solver.snapshot(argv[3],argv[5]);return 0;
    }
    if(argc>=6&&''',1)
(t/'engine.cpp').write_text(base)
import os
cached=os.environ.get('W117_PRECOMPILED_ORIGINAL_SOLVER')
if cached:
 import hashlib
 assert hashlib.sha256((t/'solver').read_bytes()).hexdigest()==cached
else:
 subprocess.run(['g++','-std=c++17','-O2',str(t/'engine.cpp'),'-o',str(t/'solver')],check=True)
exe=str(t/'solver');formula=str(root/'input/inputs/formula.cnf');goals=str(here/'exact181.goals')
subprocess.run([exe,'--census',formula,goals,str(t/'original'),'/dev/null'],check=True)
with (t/'search.log').open('w')as f:subprocess.run([exe,'--failed',formula,goals,str(t/'global.rup'),str(t/'new')],stdout=f,check=True)
def load(name):
 rows=[list(map(int,l.split()))for l in(t/name).read_text().splitlines()];return {a[0]:None if a[1]else set(a[2:-1])for a in rows}
a,b=load('original'),load('new');assert len(a)==len(b)==181 and set(a)==set(b)
impact=dict(added=[i for i in a if a[i] is not None and b[i]is None],units=[[i,sorted(b[i]-a[i])]for i in a if b[i] is not None and b[i]-a[i]])
(t/'impact.json').write_text(json.dumps(impact));print((t/'search.log').read_text(),len(impact['added']),sum(len(x)for _,x in impact['units']),flush=True)
