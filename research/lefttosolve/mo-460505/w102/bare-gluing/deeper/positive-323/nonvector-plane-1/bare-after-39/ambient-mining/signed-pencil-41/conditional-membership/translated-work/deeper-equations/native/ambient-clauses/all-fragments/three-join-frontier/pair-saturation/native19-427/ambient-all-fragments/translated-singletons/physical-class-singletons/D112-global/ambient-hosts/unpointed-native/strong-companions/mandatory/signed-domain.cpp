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
struct SignedTable { int mark; array<int,3> fam; };
struct SignedInstance {
    vector<vector<int>> shortOff;
    vector<vector<array<int,3>>> options;
    vector<int> fixedFamilies;
    explicit SignedInstance(const string &path){
        ifstream input(path);int n;input>>n;if(n<1||n>100000)throw runtime_error("family count");
        shortOff.resize(n);
        for(auto&entry:shortOff){
            int key,k;input>>key>>k;if(k<0||k>N)throw runtime_error("bad physical family");
            entry.resize(k);for(int&v:entry){input>>v;if(v<0||v>=N)throw runtime_error("bad axis");}
        }
        int fixed;input>>fixed;fixedFamilies.resize(fixed);for(int& v:fixedFamilies)input>>v;
        input>>n;options.resize(M.size());
        for(int j=0;j<n;j++){
            int id,h,q,k;input>>id>>h>>q>>k;
            if(id<0||id>=int(M.size())||M[id].h!=h||M[id].q!=q||!options[id].empty()||!k)throw runtime_error("mark");
            options[id].resize(k);
            for(auto &opt:options[id])for(int&v:opt){input>>v;if(v<0||v>=int(shortOff.size()))throw runtime_error("signed option");}
        }
        if(!input)throw runtime_error("missing signed data");
    }
    bool allowed(const State&base,int id,const array<int,3>&fam,const vector<bool>& prescribed) const {
        for(int x:M[id].pos)if(prescribed[x])return false;
        for(int f:fam)for(int x:shortOff[f]){
            if(base.present[x])return false;
            for(int y:M[id].pos)if(x==y)return false;
        }
        return true;
    }
};
int signedArc(const State&base,const string&path,const string&signedPath){
    SignedInstance paper(signedPath);ofstream out(path);
    if(base.selected.size()!=1)throw runtime_error("expected exactly one compulsory marked host");
    int donor=base.selected.front();
    vector<bool> prescribed(N,false);for(int f:paper.fixedFamilies)for(int x:paper.shortOff[f])prescribed[x]=true;
    for(int x:base.shorts)if(prescribed[x])throw runtime_error("fixed geometry and supplied long families conflict");
    vector<SignedTable>S;vector<vector<int>> ids(M.size());
    for(int i=0;i<int(M.size());i++)if(test(base.viable,i)){
        for(auto option:paper.options[i])if(paper.allowed(base,i,option,prescribed)){
            ids[i].push_back(S.size());S.push_back({i,option});
        }
    }
    int W=(S.size()+63)/64;
    vector<Field> atShort(N,Field(W)),badTable(N,Field(W)),against(paper.shortOff.size(),Field(W));
    array<Field,G> mem;for(auto&x:mem)x.resize(W);
    for(int j=0;j<int(S.size());j++){
        auto& t=S[j];U b=U(1)<<(j%64);
        for(int x:M[t.mark].pos)atShort[x][j/64]|=b;
        for(int f:t.fam)for(int x:paper.shortOff[f])badTable[x][j/64]|=b;
        for(U m=M[t.mark].groups;m;m&=m-1)mem[countr_zero(m)][j/64]|=b;
    }
    for(int f=0;f<int(against.size());f++)for(int x:paper.shortOff[f])for(int w=0;w<W;w++)against[f][w]|=atShort[x][w];
    vector<Field> together(S.size(),Field(W));
    for(int r=0;r<int(M.size());r++)if(!ids[r].empty()){
        State local=base;add(local,r);Field plain(W);
        for(int j=0;j<int(S.size());j++)if(test(local.viable,S[j].mark))plain[j/64]|=U(1)<<(j%64);
        for(int w=0;w<W;w++)for(int x:M[r].pos)plain[w]&=~badTable[x][w];
        for(int j:ids[r])for(int w=0;w<W;w++){
            auto&f=S[j].fam;together[j][w]=plain[w]&~(against[f[0]][w]|against[f[1]][w]|against[f[2]][w]);
        }
    }
    array<vector<pair<int,U>>,G> req;
    for(int g=0;g<G;g++)for(int w=0;w<W;w++)if(mem[g][w])req[g].push_back({w,mem[g][w]});
    auto countField=[](const Field& a){int n=0;for(U x:a)n+=popcount(x);return n;};
    auto closure=[&](Field live,U gs){
        int rounds=0;
        while(true){
            vector<int> drop;
            for(int w=0;w<W;w++)for(U bits=live[w];bits;bits&=bits-1){
                int i=64*w+countr_zero(bits);U needed=((U(1)<<G)-1)&~(gs|M[S[i].mark].groups);
                for(;needed;needed&=needed-1){
                    int g=countr_zero(needed);bool ok=false;
                    for(auto [k,v]:req[g])if(together[i][k]&live[k]&v){ok=true;break;}
                    if(!ok){drop.push_back(i);break;}
                }
            }
            if(drop.empty())break;
            for(int i:drop)clear(live,i);rounds++;
        }
        return pair{std::move(live),rounds};
    };
    auto absent=[&](const Field&live,U covered){
        for(int g=0;g<G;g++)if(!(covered&(U(1)<<g))){
            bool ok=false;for(auto [k,v]:req[g])if(live[k]&v){ok=true;break;}
            if(!ok)return g;
        }
        return -1;
    };
    out<<"signed_templates "<<S.size()<<" marked_rows "<<count_if(ids.begin(),ids.end(),[](auto&r){return !r.empty();})<<"\n";
    vector<bool> anyRoot(S.size()),anyA(S.size());
    int activeDonor=0;
    for(auto opt:paper.options[donor])if(paper.allowed(base,donor,opt,prescribed)){
        Field live(W,~U(0));if(S.size()%64)live.back()=(U(1)<<(S.size()%64))-1;
        for(int w=0;w<W;w++)for(int f:opt)live[w]&=~against[f][w];
        auto before=countField(live);auto [root,steps]=closure(live,base.groups);
        out<<"donor "<<activeDonor<<" "<<opt[0]<<" "<<opt[1]<<" "<<opt[2]<<" before "<<before<<" after "<<countField(root)<<" rounds "<<steps<<" missing "<<absent(root,base.groups)<<"\n";activeDonor++;
        for(int a=0;a<int(S.size());a++)if(test(root,a)){
            anyRoot[a]=true;if(!(M[S[a].mark].groups&(U(1)<<6)))continue;
            Field sub=root;for(int w=0;w<W;w++)sub[w]&=together[a][w];int n=countField(sub);
            auto [end,r]=closure(std::move(sub),base.groups|M[S[a].mark].groups);
            int missing=absent(end,base.groups|M[S[a].mark].groups);if(missing<0)anyA[a]=true;
            out<<"A "<<S[a].mark<<" "<<M[S[a].mark].h<<" "<<M[S[a].mark].q<<" "<<a<<" "<<S[a].fam[0]<<" "<<S[a].fam[1]<<" "<<S[a].fam[2]<<" before "<<n<<" after "<<countField(end)<<" rounds "<<r<<" missing "<<missing<<"\n";
        }
    }
    if(!activeDonor)out<<"zero permissible donor orientations\n";
    for(int i=0;i<int(S.size());i++)if(!anyRoot[i]||((M[S[i].mark].groups&(U(1)<<6))&&!anyA[i]))
        out<<"excluded "<<M[S[i].mark].h<<" "<<M[S[i].mark].q<<" "<<S[i].fam[0]<<" "<<S[i].fam[1]<<" "<<S[i].fam[2]<<"\n";
    return out?0:3;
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
 return signedArc(base,out,argv[6]);
}
