"""Extend the cross-mark equalities probe with a physical self-translate terminal."""
from pathlib import Path
import subprocess
hs=Path(__file__).resolve().parent
s=(hs/"compact-forest-equivalences.cpp").read_text()
s=s.replace("int main(int argc", '#include "self-translate-fragment.hpp"\nint main(int argc')
s=s.replace("    int k;while(roots>>k){","    vector<vector<int>> basePoints(M);for(int v:positives)basePoints[v/N].push_back(v%N);\n    int k;while(roots>>k){")
s=s.replace("        vector<int> cap;int capMark=-1,derived=0;","        vector<int> cap;int capMark=-1,derived=0;TranslationWitness trans;vector<pair<int,int>> paths;")
a=s.index("        }\n        out<<k",s.index("vector<vector<int>> added(M)"))
s=s[:a]+"""
            if(capMark<0) {
                vector<int> assumed(N,-1);for(int arm:arms)assumed[arm]=t;
                trans=forbiddenTranslate(added,basePoints,mask,assumed);
                if(trans.mark>=0) {
                    set<int> requested{trans.separator};
                    for(int x:trans.common){requested.insert(x);requested.insert(sumv[x][negv[trans.shift]]);}
                    for(int x:requested) {
                        int site=trans.mark*N+x;
                        if(flags[site]==1){paths.emplace_back(site,site);continue;}
                        int src=o.site[o.root(o.idx.at(labels[site]))];require(flags[src]==1,"missing positive source");
                        o.path(site,src,proof);paths.emplace_back(site,src);
                    }
                }
            }
"""+s[a:]
s=s.replace('        else{out<<"U', '''        else if(trans.mark>=0){
            out<<"T "<<trans.mark<<" "<<trans.shift<<" "<<trans.separator<<" "<<trans.exterior<<" "<<trans.common.size();
            for(int x:trans.common)out<<" "<<x;out<<" "<<paths.size();for(auto [x,y]:paths)out<<" "<<x<<" "<<y;
        }
        else{out<<"U''')
(hs/"signed-self-translate.cpp").write_text(s)
subprocess.run(["g++","-O2","-std=c++17",str(hs/"signed-self-translate.cpp"),"-o",str(hs/"signed-self-translate")],check=True)
