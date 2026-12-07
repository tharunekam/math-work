// Necessary simultaneous support for every native group at an assigned singleton base.
// Reads the rooted physical catalogue emitted by prepare-native-arc.py.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using AxisSet = std::bitset<1093>;
using Id = std::pair<int,int>;
using U = std::uint64_t;
struct Mark { int group; Id id; AxisSet pos,ordinary,bad; std::vector<int> pts; };
struct Range { int lo,hi; };
struct Pairs {std::uint16_t plus,minus;};
static Pairs extras[1093][1093];

int negated(int v) {
    int a=0;
    for (int w=1;w<2187;w*=3) a+=((3-v/w%3)%3)*w;
    return a;
}
void makeSecants() {
    std::array<int,2187> index{}; std::vector<int> axes;
    for (int v=1;v<2187;++v) if (v<negated(v)) {
        index[v]=index[negated(v)]=axes.size(); axes.push_back(v);
    }
    if (axes.size()!=1093) throw std::runtime_error("axes");
    for (int i=0;i<1093;++i) for(int j=0;j<i;++j) {
        int plus=0,minus=0;
        for (int v=1;v<2187;v*=3) {
            int x=axes[i]/v%3,y=axes[j]/v%3;
            plus+=(x+y)%3*v; minus+=(x+3-y)%3*v;
        }
        extras[i][j]=extras[j][i]={static_cast<std::uint16_t>(index[plus]),static_cast<std::uint16_t>(index[minus])};
    }
}
AxisSet forbidden(const std::vector<int>& s) {
    AxisSet f;
    for(int x:s)for(int y:s)if(x<y){f.set(extras[x][y].plus);f.set(extras[x][y].minus);}
    return f;
}
bool conflict(const Mark& m,const Mark& n) {
    if(m.id==n.id)return false;
    return (m.ordinary & (n.ordinary|n.pos)).any() || (n.ordinary&m.pos).any()
        || (m.bad&n.pos).any() || (n.bad&m.pos).any();
}
bool hasBit(U word){return word!=0;}
bool someCommon(const std::vector<U>& left,const std::vector<U>& right,
                const std::vector<U>& live,Range r) {
    for(int w=r.lo/64;w<=(r.hi-1)/64;++w) {
        U span=~U(0);
        if(w==r.lo/64)span&=(~U(0))<<(r.lo%64);
        if(w==(r.hi-1)/64 && r.hi%64)span&=(U(1)<<(r.hi%64))-1;
        if(hasBit(left[w]&right[w]&live[w]&span))return true;
    }
    return false;
}
void solve(int number,const std::vector<Mark>& raw,const std::vector<Id>& base,
           const std::vector<int>& anchors,const std::vector<Range>& groups) {
    std::map<int,int> required; AxisSet basePos,baseOrd; std::vector<int> bp=anchors;
    for(int a:anchors)basePos.set(a);
    for(Id k:base) {
        auto it=std::find_if(raw.begin(),raw.end(),[&](const auto& m){return m.id==k;});
        if(it==raw.end())throw std::runtime_error("missing base mark");
        required.emplace(k.first,k.second);basePos|=it->pos;baseOrd|=it->ordinary;
    }
    bp.clear();for(int i=0;i<1093;++i)if(basePos[i])bp.push_back(i);
    AxisSet baseBad=forbidden(bp);
    if((baseBad&basePos).any()||(baseOrd&basePos).any())throw std::runtime_error("inconsistent anchored catalogue");
    std::vector<Mark> marks=raw;
    const int n=marks.size(),words=(n+63)/64;
    std::vector<U> live(words,0);
    auto active=[&](int i){return (live[i/64]>>(i%64))&1;};
    auto clear=[&](int i){live[i/64]&=~(U(1)<<(i%64));};
    for(int i=0;i<n;++i){
        auto& m=marks[i];
        if(required.count(m.id.first)) {if(required.at(m.id.first)!=m.id.second)continue;}
        else if((m.ordinary&(basePos|baseOrd)).any() || (m.pos&(baseOrd|baseBad)).any() || (m.bad&basePos).any())continue;
        for(int x:m.pts)for(int y:bp)if(x!=y){m.bad.set(extras[x][y].plus);m.bad.set(extras[x][y].minus);}
        live[i/64]|=U(1)<<(i%64);
    }
    std::vector<std::vector<U>> edge(n,std::vector<U>(words,0));
    std::uint64_t pairs=0;
    for(int i=0;i<n;++i)if(active(i))for(int j=0;j<=i;++j)if(active(j)&&
       (i==j || (marks[i].group!=marks[j].group && !conflict(marks[i],marks[j])))){
        edge[i][j/64]|=U(1)<<(j%64);edge[j][i/64]|=U(1)<<(i%64);
        if(i!=j)++pairs;
    }
    for(int round=0;;++round){
        int removed=0;std::uint64_t edgesRemoved=0;
        for(int i=0;i<n;++i)if(active(i)){
            for(Range r:groups)if(!someCommon(edge[i],edge[i],live,r)){
                clear(i);++removed;break;
            }
        }
        // Each compatible pair must admit a compatible choice in every third group.
        for(int i=0;i<n;++i)if(active(i))for(int j=0;j<i;++j)
          if(active(j)&&((edge[i][j/64]>>(j%64))&1)){
            for(Range r:groups)if(!someCommon(edge[i],edge[j],live,r)){
                edge[i][j/64]&=~(U(1)<<(j%64));edge[j][i/64]&=~(U(1)<<(i%64));
                ++edgesRemoved;break;
            }
        }
        int count=0,empty=0;for(int i=0;i<n;++i)count+=active(i);
        for(Range r:groups){bool ok=false;for(int j=r.lo;j<r.hi;++j)ok|=active(j);empty+=!ok;}
        std::cout<<number<<'\t'<<round<<'\t'<<count<<'\t'<<removed<<'\t'<<edgesRemoved<<'\t'<<empty<<'\t'<<pairs<<'\n'<<std::flush;
        if(empty || (!removed&&!edgesRemoved))break;
    }
}
int main(int argc,char** argv){
    if(argc!=2)throw std::runtime_error("expected exact physical input");
    makeSecants();std::ifstream f(argv[1]);std::string line;std::vector<int> anchors;
    std::vector<Mark> marks;std::vector<std::vector<Id>> bases;
    while(std::getline(f,line)){
        std::istringstream in(line);std::string kind;in>>kind;
        if(kind=="anchors"){int a;while(in>>a)anchors.push_back(a);}
        else if(kind=="mark"){
            Mark m;in>>m.group>>m.id.first>>m.id.second;
            for(int j=0;j<13;++j){int a;if(!(in>>a)||a<0||a>=1093)throw std::runtime_error("bad mark axes");
                if(m.id.second&(1<<j)){m.pos.set(a);m.pts.push_back(a);}else m.ordinary.set(a);}
            if(m.pts.size()!=4)throw std::runtime_error("wrong quadrangle size");
            m.bad=forbidden(m.pts);marks.push_back(m);
        }else if(kind=="base"){std::vector<Id> b;int h,q;while(in>>h>>q)b.emplace_back(h,q);bases.push_back(b);}
        else throw std::runtime_error("unexpected entry");
    }
    if(!f.eof()||marks.size()!=3354||bases.size()!=6)throw std::runtime_error("incomplete rooted input");
    std::vector<Range> groups;
    for(int i=0;i<int(marks.size());){
        int j=i+1;while(j<int(marks.size()) && marks[j].group==marks[i].group)++j;
        groups.push_back({i,j});i=j;
    }
    if(groups.size()!=37)throw std::runtime_error("missing group");
    std::cout<<"base\tround\tlive_marks\tremoved_marks\tremoved_pairs\tempty_groups\tinitial_pairs\n";
    for(int i=0;i<int(bases.size());++i) solve(i+1,marks,bases[i],anchors,groups);
}
