"""Instrument the no-intersection replay to extract candidate sparse global cell premises.

These cells are only a proposed sufficient submask. Rerun the original unmodified
independent.cpp against that submask and require all 2187 roots to be exhaustively excluded.
"""
from pathlib import Path
import sys
p=Path(sys.argv[1]);s=(p/'independent.cpp').read_text()
def once(a,b):
    global s
    assert s.count(a)==1
    s=s.replace(a,b)
once('int explore(Node st){', '''
vector<unsigned char> used;
void collect(const Table& D,int d,int t) {
    if(t==d||t==opp[d]||(t&&D[pr[t]]==0))return;
    vector<int> refs;
    for(int a:{d,int(pr[add(d,t)]),int(pr[sub(d,t)])}){
        if((D[a]>=0&&D[a]!=t)||(!t&&nonshort[a]))return;
        int k=a*n+t;
        if(mask[k>>3]>>(k%8)&1)refs.push_back(k);
    }
    if(refs.empty())return;
    sort(refs.begin(),refs.end());int k=refs.front();
    used[k>>3]|=1<<(k%8);
}
void collectGroup(const Node& st,const Group& g){
    int d=g.first;int first=add(g.second.front(),d);
    const auto consume=[&](int z){
        int t=sub(z,first),extra=0;
        for(int a:g.second){
            int other=add(add(a,d),t);
            if(!allowed[other])return;
            if(!st.has[other]&&++extra>(int)(27-st.points.size()))return;
        }
        collect(st.D,d,t);
    };
    if(st.points.size()==27)for(int z:st.points)consume(z);
    else {for(int z:required)consume(z);for(int z:eligible)consume(z);}
}
int explore(Node st){''')
once('if(!w)return endcase(5);','if(!w){collectGroup(st,g[i]);return endcase(5);}')
once('if(cand.empty())return endcase(6);','if(cand.empty()){collectGroup(st,g[i]);return endcase(6);}')
once('int d=g[chosen].first;reverse','collectGroup(st,g[chosen]);int d=g[chosen].first;reverse')
once('makeCaches();','used.resize(mask.size());makeCaches();')
once('if(!admissible(st.D,d,t)||!point', 'if(allowed[sub(t,add(1376,9))]&&allowed[sub(t,add(670,1583))])collect(st.D,d,t);\n        if(!admissible(st.D,d,t)||!point')
once('return !out;','ofstream reduced(string(argv[6])+".mask",ios::binary);reduced.write((const char*)used.data(),used.size());return !out||!reduced;')
(p/'instrumented.cpp').write_text(s)
