"""Export original-coordinate positive witnesses for all sites gained by each short assumption."""
from pathlib import Path
import subprocess
hs=Path(__file__).resolve().parent
s=(hs/"compact-forest-equivalences.cpp").read_text()
s=s.replace("vector<int> cap;int capMark", "vector<pair<int,int>> gained;vector<int> cap;int capMark")
needle="added[v/N].push_back(v);derived++;"
s=s.replace(needle,needle+"int src=o.site[o.root(j)];gained.emplace_back(v,src);o.path(v,src,proof);")
s=s.replace('else{out<<"U\\n";out.flush();continue;}', 'else{out<<"P "<<gained.size();for(auto [v,src]:gained)out<<" "<<v<<" "<<src;}')
out=hs/"export-short-positive.cpp";out.write_text(s)
subprocess.run(["g++","-std=c++17","-O2",str(out),"-o",str(hs/"export-short-positive")],check=True)
