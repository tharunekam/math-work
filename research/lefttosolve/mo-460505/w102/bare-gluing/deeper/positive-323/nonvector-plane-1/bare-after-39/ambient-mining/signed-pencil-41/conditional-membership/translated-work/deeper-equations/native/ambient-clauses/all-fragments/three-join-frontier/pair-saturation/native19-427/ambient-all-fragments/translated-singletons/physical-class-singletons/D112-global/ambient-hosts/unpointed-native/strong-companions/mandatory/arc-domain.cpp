// Derived from repair-native-packing.cpp. Keep the original mark IDs; intersect
// stable row compatibility sets and update ternary secants with every addition.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int N=1093,G=37;
using Field=vector<U>;
struct Mark {int h,q; U groups; array<int,4> pos; array<int,9> ord;};
struct State {Field viable;vector<int> selected,shorts;array<bool,N> present{};U groups=0;};
vector<Mark>M;
vector<Field> compatible;
array<vector<int>,N> rowsShort,rowsOrd,rowsPairSec;
array<Field,G> groupRows;
array<array<array<short,2>,N>,N> secants;
array<vector<int>,N> banned;
array<bool,N> fixedLong{};
int words;
mt19937 rng;
int sample(int n){return uniform_int_distribution<int>(0,n-1)(rng);}
void clear(Field& bits,int i){bits[i/64]&=~(U(1)<<(i%64));}
bool test(const Field& bits,int i){return bits[i/64]&(U(1)<<(i%64));}
void remove(Field& b,const vector<int>& v){for(int i:v)clear(b,i);}
int score(U g){return popcount(g);}
int op(int a,int b,int sign){int out=0,p=1;while(a||b){out+=((a%3+sign*(b%3)+3)%3)*p;a/=3;b/=3;p*=3;}return out;}
void add(State& s,int i){
 auto &m=M[i];s.groups|=m.groups;s.selected.push_back(i);
 for(int k=0;k<words;k++)s.viable[k]&=compatible[i][k];
 for(int x:m.pos){
   if(s.present[x])continue;
   for(int y:s.shorts)for(int h:secants[x][y])remove(s.viable,rowsShort[h]);
   s.present[x]=true;s.shorts.push_back(x);
 }
}
void applyFixed(State& s,int x){
 if(s.present[x])return;
 remove(s.viable,rowsOrd[x]);remove(s.viable,rowsPairSec[x]);
 for(int y:banned[x])remove(s.viable,rowsShort[y]);
 for(int y:s.shorts)for(int h:secants[x][y])remove(s.viable,rowsShort[h]);
 s.present[x]=true;s.shorts.push_back(x);
}
U coverage(const vector<int>& a){U g=0;for(int id:a)g|=M[id].groups;return g;}
int overlap(const Field& a,const Field& b){int n=0;for(int i=0;i<words;i++)n+=popcount(a[i]&b[i]);return n;}
void writeBest(const string& out,int source,int iter,const State& s){
 ofstream f(out);f<<source<<' '<<iter<<' '<<score(s.groups)<<'\n';
 for(int i:s.selected)f<<M[i].h<<' '<<M[i].q<<'\n';
}
struct ArcRejection {int row, group, round;};
int fieldCount(const Field& f) {int n=0;for(U w:f)n+=popcount(w);return n;}
bool supported(const Field &first,const Field &live,const vector<pair<int,U>> &g) {
    for(auto [i,mask]:g)if(first[i]&live[i]&mask)return true;
    return false;
}
struct ArcSearch {
    vector<Field> across;
    array<vector<pair<int,U>>,G> shortGroup;
    explicit ArcSearch(const State& origin):across(M.size()) {
        for(int g=0;g<G;g++)for(int w=0;w<words;w++)
            if(groupRows[g][w])shortGroup[g].push_back({w,groupRows[g][w]});
        for(int i=0;i<int(M.size());i++)if(test(origin.viable,i)) {
            State after=origin;add(after,i);across[i]=std::move(after.viable);
        }
    }
    vector<ArcRejection> eliminate(Field& live,U covered) const {
        vector<ArcRejection> removed;
        for(int round=0;;round++){
            vector<pair<int,int>> next;
            for(int i=0;i<int(M.size());i++)if(test(live,i)){
                U need=((U(1)<<G)-1)&~(covered|M[i].groups);
                for(;need;need&=need-1){
                    int k=countr_zero(need);
                    if(!supported(across[i],live,shortGroup[k])){next.push_back({i,k});break;}
                }
            }
            if(next.empty())return removed;
            for(auto [i,k]:next){clear(live,i);removed.push_back({i,k,round});}
        }
    }
    int missing(const Field& live,U covered) const {
        for(int k=0;k<G;k++)if(!(covered&(U(1)<<k))){
            bool seen=false;
            for(auto [i,word]:shortGroup[k])if(word&live[i]){seen=true;break;}
            if(!seen)return k;
        }
        return -1;
    }
};
int examineArc(const State& base,const string& path) {
    ofstream out(path);ArcSearch exact(base);auto initial=base.viable;
    auto discarded=exact.eliminate(initial,base.groups);
    out<<"root "<<fieldCount(base.viable)<<" "<<fieldCount(initial)<<" "<<exact.missing(initial,base.groups)<<"\n";
    for(auto z:discarded)out<<"remove "<<z.round<<" "<<M[z.row].h<<" "<<M[z.row].q<<" "<<z.group<<"\n";
    int tested=0,dead=0;
    for(int a=0;a<int(M.size());a++)if(test(initial,a)&&(M[a].groups&(U(1)<<6))){
        State state=base;state.viable=initial;add(state,a);
        auto before=fieldCount(state.viable);auto drop=exact.eliminate(state.viable,state.groups);
        int missing=exact.missing(state.viable,state.groups);
        out<<"group15 "<<a<<" "<<M[a].h<<" "<<M[a].q<<" "<<before<<" "<<fieldCount(state.viable)<<" "<<missing<<"\n";
        tested++;dead+=(missing>=0);
    }
    out<<"summary "<<tested<<" "<<dead<<"\n";
    return out ? 0 : 3;
}

int main(int argc,char **argv){
 if(argc!=6 && argc!=7)return 2;
 const bool blend=argc==7 && string(argv[6])=="blend";
 const bool eject=argc==7 && (string(argv[6])=="eject" || blend);
 ifstream in(argv[1]),rules(argv[2]);string out=argv[3];int rounds=stoi(argv[4]);rng.seed(stoul(argv[5]));
 array<int,N> axes;array<int,2187> idx{};
 for(int i=0;i<N;i++){in>>axes[i];idx[axes[i]]=i;idx[op(0,axes[i],-1)]=i;}
 for(int i=0;i<N;i++)for(int j=0;j<i;j++)secants[i][j]=secants[j][i]={(short)idx[op(axes[i],axes[j],1)],(short)idx[op(axes[i],axes[j],-1)]};
 int na,nm;in>>na;vector<int> anchors(na);for(int &a:anchors)in>>a;
 in>>nm;M.resize(nm);words=(nm+63)/64;for(auto& g:groupRows)g.resize(words);
 for(int i=0;i<nm;i++){
   auto& m=M[i];in>>m.h>>m.q>>m.groups;
   int p=0,o=0;
   for(int k=0,x;k<13;k++){in>>x;if((m.q>>k)&1){m.pos[p++]=x;rowsShort[x].push_back(i);}else{m.ord[o++]=x;rowsOrd[x].push_back(i);}}
   if(p!=4||o!=9)return 3;
   for(auto a:m.pos)for(auto b:m.pos)if(a<b)for(int c:secants[a][b])rowsPairSec[c].push_back(i);
   for(U u=m.groups;u;u&=u-1)groupRows[countr_zero(u)][i/64]|=U(1)<<(i%64);
 }
 State base;base.viable.assign(words,~U(0));if(nm%64)base.viable.back()=(U(1)<<(nm%64))-1;
 int n;rules>>n;for(int j=0,x;j<n;j++){rules>>x;fixedLong[x]=true;remove(base.viable,rowsShort[x]);}
 rules>>n;for(int j=0,x;j<n;j++){rules>>x;clear(base.viable,x);}
 rules>>n;for(int j=0,x,y;j<n;j++){rules>>x>>y;banned[x].push_back(y);banned[y].push_back(x);}
 for(int i=0;i<nm;i++)for(int x:M[i].pos)for(int y:M[i].pos)if(x<y && find(banned[x].begin(),banned[x].end(),y)!=banned[x].end())clear(base.viable,i);
 for(int x:anchors)applyFixed(base,x);
 compatible.resize(nm,base.viable);
 for(int i=0;i<nm;i++){
   auto& m=M[i];auto& v=compatible[i];
   for(U g=m.groups;g;g&=g-1){auto& F=groupRows[countr_zero(g)];for(int j=0;j<words;j++)v[j]&=~F[j];}
   for(int a:m.ord){remove(v,rowsShort[a]);remove(v,rowsOrd[a]);}
   for(int a:m.pos){
     remove(v,rowsOrd[a]);remove(v,rowsPairSec[a]);for(int b:banned[a])remove(v,rowsShort[b]);
     for(int b:m.pos)if(a<b)for(int c:secants[a][b])remove(v,rowsShort[c]);
   }
 }
 rules>>n;set<int> fixed;for(int j=0,i;j<n;j++){rules>>i;fixed.insert(i);if(!test(base.viable,i))return 4;add(base,i);}
 return examineArc(base,out);
}
