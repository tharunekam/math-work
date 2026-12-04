"""Run the existing triangular-lattice lens solver at eight sites with W<=24."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

seed=Path(__file__).resolve().parents[1]/'eisenstein'/'diameter_search.cpp'
code=seed.read_text()
a='  bool found=false;';assert code.count(a)==1
code=code.replace(a,'  int minWitnesses=1000; long long geometries=0;\n'+a)
a='      found=true; cout<<"WITNESS "'
assert code.count(a)==1
code=code.replace(a,'''      int total=0;
      for(int center:chosen) {
        map<int,int> counts;
        for(int vertex:chosen) if(vertex!=center) ++counts[dist[center][vertex]];
        for(auto [length,number]:counts) total+=number*(number-1)/2;
      }
      ++geometries;
      minWitnesses=min(minWitnesses,total);
      if(total>24) return;
      cout<<"INTERNAL_W "<<total<<endl;
      found=true; cout<<"WITNESS "''')
a='<<" found="<<s.found<<endl;';assert code.count(a)==1
code=code.replace(a,'<<" shapes="<<s.geometries<<" minimum_W="<<s.minWitnesses<<" found="<<s.found<<endl;')
lo,hi=map(int,sys.argv[1:3])
with TemporaryDirectory() as tmp:
    cpp=Path(tmp)/'filter.cpp';exe=Path(tmp)/'filter';cpp.write_text(code)
    run(['g++','-std=c++20','-O3','-Wall','-Wextra',str(cpp),'-o',str(exe)],check=True)
    run([str(exe),str(lo),str(hi),'5','8'],check=True)
