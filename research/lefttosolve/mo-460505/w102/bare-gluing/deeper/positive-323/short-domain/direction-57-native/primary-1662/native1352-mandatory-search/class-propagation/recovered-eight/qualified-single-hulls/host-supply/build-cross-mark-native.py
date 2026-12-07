"""Build simultaneous signed-native hypothesis mode of the same cross-fragment kernel."""
from pathlib import Path
import sys,subprocess
base = Path(__file__).resolve().parent
s=(base/"compact-forest-equivalences.cpp").read_text()
a=s.index("    int k;while(roots>>k){")
b=s.index("        for(int v:positives){",a)
s=s[:a]+'''    int k,count;while(roots>>k>>count){
        require(count>0&&count<14,"wrong number of added signed families");
        set<array<int,3>> offsets;
        array<int,N> locallyFixed{};
        for(int j=0;j<count;j++){
            int key;require(bool(roots>>key),"missing signed host entry");
            int d=key/N,t=key%N;set<int> arms;
            for(int e:{d,int(sumv[d][t]),int(sumv[d][negv[t]])})arms.insert(min(e,negv[e]));
            require(*arms.begin()==d && !arms.count(0) && arms.size()==(t?3u:1u),"noncanonical signed root");
            for(int e:arms){
                require(fixedSum[e]<0 && !locallyFixed[e] && !(mask[(e*N+t)/8]&(1<<((e*N+t)%8))),"overlap or excluded row");
                locallyFixed[e]=1;
                for(int q:{e,negv[e]}){
                    int z=sumv[t][negv[q]];require(z && q!=z,"bad line coordinates");
                    offsets.insert({min(q,z),max(q,z),t});
                }
            }
        }
        Overlay o;set<int> proof;int pos=-1,ext=-1;long long checked=0;
'''+s[b:]
s=s.replace("for(auto [a,b]:offsets)","for(auto [a,b,t]:offsets)")
s=s.replace("for(auto ab:offsets)moves.insert({ab.first,ab.second,t});","moves.insert(offsets.begin(),offsets.end());")
dest=base/"cross-mark-native.cpp";dest.write_text(s)
subprocess.run(["g++","-std=c++17","-O2",str(dest),"-o",str(base/"cross-mark-native")],check=True)
