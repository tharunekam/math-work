// Conditional signed translated-line feasibility for a prescribed nonvector plane in F_3^7.
// The exhaustive branch domain is an intersection of shifted point-domain bitsets.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int n=2187,W=(n+63)/64;
using Bits=array<uint64_t,W>;
using Table=array<int16_t,n>;
using Group=pair<int,vector<int>>;
int16_t plusT[n][n],opp[n],pr[n];
int add(int x,int y){return plusT[x][y];}
int sub(int x,int y){return plusT[x][opp[y]];}
Bits choices[n],domainT[n];
bitset<n> allowed,nonshort;
vector<unsigned char> mask;
vector<int> arrows[n],required,eligible,control;
Table initial;
bool arrowRule,overlapRule;
long long limit,nodes,stats[12];
vector<int> candidate;
Table candidateSums;
int endcase(int k){stats[k]++;return 0;}
bool admissible(const Table& D,int d,int t){
    if(t==d||t==opp[d]||(t&&D[pr[t]]==0))return false;
    int ds[]={d,pr[add(d,t)],pr[sub(d,t)]};
    for(int a:ds){
        int k=a*n+t;
        if((D[a]>=0&&D[a]!=t)||(!t&&nonshort[a])||(mask[k>>3]>>(k&7)&1))return false;
    }
    return true;
}
void assign(Table& D,int d,int t){D[d]=D[pr[add(d,t)]]=D[pr[sub(d,t)]]=t;}
struct Node{Table D;bitset<n> has;vector<int> points;};
bool point(Node& st,int x){
    if(st.has[x])return true;
    if(!allowed[x]||st.points.size()>=27)return false;
    st.has[x]=1;st.points.push_back(x);return true;
}
void init(){
    for(int x=0;x<n;x++)for(int y=0;y<n;y++)plusT[x][y]=3*plusT[x/3][y/3]+(x+y)%3;
    for(int x=0;x<n;x++){opp[x]=add(x,x);pr[x]=min<int>(x,opp[x]);}
}
void makeCaches(){
    for(int d=0;d<n;d++){
        choices[d]={};domainT[d]={};
        for(int t=0;t<n;t++){
            unsigned long long b=1ULL<<(t%64);
            if(allowed[add(d,t)])domainT[d][t/64]|=b;
            if(d==pr[d]&&d&&admissible(initial,d,t))choices[d][t/64]|=b;
        }
    }
}
vector<Group> groups(const Node& st){
    array<int,n> idx;idx.fill(-1);
    vector<Group> g;
    for(int a:st.points)for(int b:st.points){
        if(a==b)continue;
        int d=sub(a,b);
        if(d!=pr[d])continue; // a ranges exactly once over P intersect (P+d)
        int& i=idx[d];
        if(i<0){i=(int)g.size();g.push_back({d,{}});}
        g[i].second.push_back(a);
    }
    return g;
}
// Negative = no surviving node; zero = closed 27; positive = unseen signed variables remain.
int close(Node& st,vector<Group>& g){
    for(;;){
        auto old=st.points.size();bool changed=false;
        for(size_t i=0;i<st.points.size();i++){
            int a=st.points[i];
            if(arrowRule)for(int x:arrows[a])if(!point(st,x))return -1-endcase(0);
            for(size_t j=0;j<i;j++){
                int b=st.points[j];int t=st.D[pr[sub(a,b)]];
                if(t>=0&&!point(st,sub(t,add(a,b))))return -1-endcase(1);
            }
        }
        g=groups(st);
        if(overlapRule)for(const auto& kv:g){
            int d=kv.first;const auto& top=kv.second;
            if(top.size()<3)continue;
            int x=top[0],y=top[1],z=top[2],e=pr[sub(x,y)],t=add(x,add(y,z));
            bool singleLine=top.size()==3&&admissible(st.D,e,t);
            bool period=admissible(st.D,d,0);
            if(period){
                auto ext=st.has;
                for(int a:st.points){ext.set(add(a,d));ext.set(sub(a,d));}
                period=(ext&~allowed).none()&&ext.count()<=27;
            }
            if(!period&&!singleLine)return -1-endcase(2);
            if(!singleLine){
                if(st.D[d]<0){assign(st.D,d,0);changed=true;}
                // Indexed access only: point() can reallocate; do not retain references.
                for(size_t i=0;i<st.points.size();i++){
                    int a=st.points[i];
                    if(!point(st,add(a,d))||!point(st,sub(a,d)))return -1-endcase(3);
                }
            }else if(!period&&st.D[e]<0){assign(st.D,e,t);changed=true;}
        }
        if(old!=st.points.size()||changed)continue;
        g.erase(remove_if(g.begin(),g.end(),[&](const Group& v){return st.D[v.first]>=0;}),g.end());
        if(g.empty())return st.points.size()==27?0:-1-endcase(4);
        return 1;
    }
}
Bits coarse(const Group& g){
    Bits b=choices[g.first];
    for(int top:g.second){auto& f=domainT[add(top,g.first)];for(int k=0;k<W;k++)b[k]&=f[k];}
    return b;
}
int weight(const Bits& b){int k=0;for(auto w:b)k+=__builtin_popcountll(w);return k;}
int explore(Node st){
    if(nodes>=limit)return -1;
    nodes++;
    vector<Group> g;
    int shape=close(st,g);
    if(shape<0)return 0;
    if(!shape){candidate=st.points;candidateSums=st.D;return 1;}
    vector<pair<pair<int,int>,int>> rank;
    for(int i=0;i<(int)g.size();i++){
        int w=weight(coarse(g[i]));
        if(!w)return endcase(5);
        rank.push_back({{w,-g[i].first},i});
    }
    sort(rank.begin(),rank.end());
    size_t best=9999;int chosen=-1;vector<int> sums;
    for(size_t j=0;j<rank.size()&&j<12;j++){
        int i=rank[j].second,d=g[i].first;auto bits=coarse(g[i]);vector<int> cand;
        for(int k=0;k<W;k++)while(bits[k]){
            int t=64*k+__builtin_ctzll(bits[k]);bits[k]&=bits[k]-1;
            if(!admissible(st.D,d,t))continue;
            int extra=0;
            // For fixed d,t, the physical third corresponding to top a is a+d+t.
            for(int a:g[i].second)extra+=!st.has[add(add(a,d),t)];
            if(extra<=(int)(27-st.points.size()))cand.push_back(t);
        }
        if(cand.empty())return endcase(6);
        if(cand.size()<best){chosen=i;best=cand.size();sums=std::move(cand);}
        if(best==1)break;
    }
    int d=g[chosen].first;reverse(sums.begin(),sums.end());
    stats[7]++;
    for(int t:sums){
        Node child=st;assign(child.D,d,t);
        // All translated occurrences are recomputed by close.
        int out=explore(std::move(child));
        if(out!=0)return out;
    }
    return 0;
}
vector<int> readlist(ifstream& in){
    int count;if(!(in>>count)||count<0)throw runtime_error("input truncation");
    vector<int> a(count);for(auto& x:a)if(!(in>>x)||x<0||x>=n)throw runtime_error("bad value");
    return a;
}
int main(int argc,char** argv){
    if(argc!=9)throw runtime_error("data.txt mask.bin nodes-per-sum arrows[0|1] overlaps[0|1] output.tsv first last");
    init();ifstream in(argv[1]);initial.fill(-1);
    required=readlist(in);eligible=readlist(in);
    for(int x:readlist(in))nonshort.set(x);
    auto pairs=readlist(in),impl=readlist(in);control=readlist(in);
    for(size_t i=0;i<pairs.size();i+=2)initial[pairs[i]]=pairs[i+1];
    for(size_t i=0;i<impl.size();i+=2)arrows[impl[i]].push_back(impl[i+1]);
    ifstream file(argv[2],ios::binary);mask.assign(istreambuf_iterator<char>(file),{});
    if(mask.size()!=(n*n+7)/8)throw runtime_error("bad mask");
    limit=stoll(argv[3]);arrowRule=stoi(argv[4]);overlapRule=stoi(argv[5]);
    for(int a:required)allowed.set(a);
    for(int a:eligible)allowed.set(a);
    if(allowed.count()>659||required.size()<17||required.size()>27)throw runtime_error("wrong P1 provenance");
    makeCaches();
    ofstream out(argv[6]);
    for(int t=stoi(argv[7]);t<stoi(argv[8]);t++){
        candidate.clear();
        Node st;st.D=initial;
        for(int x:required)if(!point(st,x))throw runtime_error("bad mandatory points");
        int d=1334;
        vector<pair<int,int>> roots={{1132,530},{1376,42},{1860,1258}};
        bool valid=admissible(st.D,d,t);
        for(auto [a,b]:roots){if(sub(a,b)!=d||!st.has[a]||!st.has[b])throw runtime_error("signed root difference");
            if(!point(st,sub(t,add(a,b))))valid=false;}
        if(!valid){
            out<<t<<" STATIC 0\n";continue;
        }
        assign(st.D,d,t);nodes=0;fill(begin(stats),end(stats),0);
        int r=explore(std::move(st));
        out<<t<<' '<<(r<0?"UNRESOLVED":r?"POSITIVE":"EXCLUDED")<<' '<<nodes;
        for(auto v:stats)out<<' '<<v;
        if(r==1){for(int x:candidate)out<<' '<<x;out<<" S";for(int d=1;d<n;d++)if(candidateSums[d]>=0)out<<' '<<d<<' '<<candidateSums[d];}out<<endl;
    }
    return !out;
}
