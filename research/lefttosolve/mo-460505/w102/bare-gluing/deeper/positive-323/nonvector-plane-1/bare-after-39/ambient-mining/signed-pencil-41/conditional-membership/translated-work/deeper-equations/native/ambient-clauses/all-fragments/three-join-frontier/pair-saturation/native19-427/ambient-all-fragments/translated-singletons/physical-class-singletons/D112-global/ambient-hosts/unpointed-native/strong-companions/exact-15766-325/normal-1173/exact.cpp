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
struct State {Field viable;vector<int> selected,shorts;vector<unsigned> options;array<bool,N> present{};U groups=0;};
vector<Mark>M;
vector<Field> compatible;
array<vector<int>,N> rowsShort,rowsOrd,rowsPairSec;
array<Field,G> groupRows;
array<array<array<short,2>,N>,N> secants;
array<vector<int>,N> banned;
array<bool,N> fixedLong{};
int words;
array<vector<int>,G> activeGroupWords;
size_t fixedShortCount=0;
vector<array<unsigned,N>> allowed;
vector<unsigned> fullOptions;
unsigned optionsFor(const State& s,int i){
 unsigned a=fullOptions[i];
 for(int x:M[i].pos)a&=allowed[i][x];
 for(size_t k=fixedShortCount;k<s.shorts.size();++k)a&=allowed[i][s.shorts[k]];
 return a;
}
unsigned narrow(unsigned op,int host,int addMark){
 for(int x:M[addMark].pos)op&=allowed[host][x];
 return op;
}
bool signedFits(const State& s,int i){
 if(!optionsFor(s,i))return false;
 for(size_t j=0;j<s.selected.size();j++)if(!narrow(s.options[j],s.selected[j],i))return false;
 return true;
}
void clear(Field& bits,int i){bits[i/64]&=~(U(1)<<(i%64));}
bool test(const Field& bits,int i){return bits[i/64]&(U(1)<<(i%64));}
void remove(Field& b,const vector<int>& v){for(int i:v)clear(b,i);}
int score(U g){return popcount(g);}
int op(int a,int b,int sign){int out=0,p=1;while(a||b){out+=((a%3+sign*(b%3)+3)%3)*p;a/=3;b/=3;p*=3;}return out;}
void add(State& s,int i){
 auto &m=M[i];
 for(size_t j=0;j<s.selected.size();j++)s.options[j]=narrow(s.options[j],s.selected[j],i);
 s.options.push_back(optionsFor(s,i));s.groups|=m.groups;s.selected.push_back(i);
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

#include <sstream>
#include <stdexcept>
#include <string>
#include <limits>
#include <tuple>
#include <iomanip>
State initialize(const char* domains,const char* restrictions,const char* tables) {
 ifstream in(domains),rules(restrictions); if (!in || !rules) throw runtime_error("input missing");
 array<int,N> axes;array<int,2187> idx{};
 for(int i=0;i<N;i++){in>>axes[i];idx[axes[i]]=i;idx[op(0,axes[i],-1)]=i;}
 for(int i=0;i<N;i++)for(int j=0;j<i;j++)secants[i][j]=secants[j][i]={(short)idx[op(axes[i],axes[j],1)],(short)idx[op(axes[i],axes[j],-1)]};
 int na,nm;in>>na;vector<int> anchors(na);for(int &a:anchors)in>>a;
 in>>nm;M.resize(nm);words=(nm+63)/64;for(auto& g:groupRows)g.resize(words);
 for(int i=0;i<nm;i++){
   auto& m=M[i];in>>m.h>>m.q>>m.groups;
   int p=0,o=0;
   for(int k=0,x;k<13;k++){in>>x;if((m.q>>k)&1){m.pos[p++]=x;rowsShort[x].push_back(i);}else{m.ord[o++]=x;rowsOrd[x].push_back(i);}}
   if(p!=4||o!=9)throw runtime_error("initialization 3");
   for(auto a:m.pos)for(auto b:m.pos)if(a<b)for(int c:secants[a][b])rowsPairSec[c].push_back(i);
   for(U u=m.groups;u;u&=u-1)groupRows[countr_zero(u)][i/64]|=U(1)<<(i%64);
 }
 State base;base.viable.assign(words,~U(0));if(nm%64)base.viable.back()=(U(1)<<(nm%64))-1;
 int n;rules>>n;for(int j=0,x;j<n;j++){rules>>x;fixedLong[x]=true;remove(base.viable,rowsShort[x]);}
 rules>>n;for(int j=0,x;j<n;j++){rules>>x;clear(base.viable,x);}
 rules>>n;for(int j=0,x,y;j<n;j++){rules>>x>>y;banned[x].push_back(y);banned[y].push_back(x);}
 for(int i=0;i<nm;i++)for(int x:M[i].pos)for(int y:M[i].pos)if(x<y && find(banned[x].begin(),banned[x].end(),y)!=banned[x].end())clear(base.viable,i);
 for(int x:anchors)applyFixed(base,x);
 ifstream companion(tables);
 int nf;companion>>nf;vector<vector<int>> blockedBy(nf);
 for(int f=0;f<nf;f++){int key,k;companion>>key>>k;blockedBy[f].resize(k);for(int& x:blockedBy[f])companion>>x;}
 int priorf;companion>>priorf;
 for(int k=0;k<priorf;k++){int id;companion>>id;for(int x:blockedBy[id]){if(base.present[x])throw runtime_error("initialization 12");remove(base.viable,rowsShort[x]);}}
 allowed.resize(nm);fullOptions.resize(nm);int countNative;companion>>countNative;
 for(int k=0;k<countNative;k++){
   int id,h,q,nt;companion>>id>>h>>q>>nt;
   if(M[id].h!=h||M[id].q!=q||nt>31)throw runtime_error("initialization 13");
   fullOptions[id]=(1U<<nt)-1;allowed[id].fill(fullOptions[id]);
   for(int o=0;o<nt;o++)for(int r=0;r<3;r++){
     int f;companion>>f;for(int x:blockedBy[f])allowed[id][x]&=~(1U<<o);
   }
 }
 if(!companion)throw runtime_error("initialization 14");
 for(int i=0;i<nm;i++)if(!optionsFor(base,i))clear(base.viable,i);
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
 rules>>n;set<int> fixed;for(int j=0,i;j<n;j++){rules>>i;fixed.insert(i);if(!test(base.viable,i)||!signedFits(base,i))throw runtime_error("initialization 4");add(base,i);}
 for(int i=0;i<nm;i++)if(test(base.viable,i)&&!signedFits(base,i))clear(base.viable,i);
 if(!in || !rules)throw runtime_error("broken input");
 return base;
}
constexpr U target=(U(1)<<G)-1;
using Candidates=vector<int>;

Candidates domain(const State& s,int g,int cutoff) {
 Candidates ids;
 for(int w:activeGroupWords[g])for(U u=s.viable[w]&groupRows[g][w];u;u&=u-1){
   int id=64*w+countr_zero(u);
   if(signedFits(s,id)){
     ids.push_back(id);
     if((int)ids.size()>=cutoff)return ids;
   }
 }
 return ids;
}
pair<int,Candidates> choose(const State& s) {
 array<pair<int,int>,G> order; int used=0;
 for(U groups=target^s.groups;groups;groups&=groups-1){
   int g=countr_zero(groups),n=0;
   for(int w:activeGroupWords[g])n+=popcount(s.viable[w]&groupRows[g][w]);
   if(n==0)return {g,{}};
   order[used++]={n,g};
 }
 if(!used)return {-1,{}};
 sort(order.begin(),order.begin()+used);
 // The first eight by geometric domain are compared exactly. Choosing any
 // uncovered group is sound; complete alternatives are retained for the winner.
 auto best=domain(s,order[0].second,numeric_limits<int>::max());
 int group=order[0].second;
 for(int j=1;j<min(used,8) && !best.empty();j++){
    auto other=domain(s,order[j].second,(int)best.size());
    if(other.size()<best.size()){best=move(other);group=order[j].second;}
 }
 return {group,move(best)};
}
struct Audit {
 uint64_t hash=14695981039346656037ull;
 long long budget,nodes=0,dead=0,branches=0,open=0,solved=0;
 bool trace=false,emitOpen=false;
 void push(uint64_t v){hash=(hash^v)*1099511628211ull;}
 void record(char kind,const vector<int>& path,int group=-1,const Candidates& ids={}){
   cout<<kind<<" "<<path.size();
   for(int v:path)cout<<" "<<v;
   if(kind=='X'){cout<<" "<<group<<" "<<ids.size();for(int v:ids)cout<<" "<<v;}
   cout<<"\n";
 }
 void visit(const State& s,vector<int>& path) {
   if(nodes>=budget){open++;if(emitOpen)record('O',path);return;}
   nodes++;
   auto [group,ids]=choose(s);
   if(group<0){solved++;push(0x40000);record('W',path);return;}
   push(0x10000+group);push(ids.size());
   if(trace)record('X',path,group,ids);
   if(ids.empty()){dead++;return;}
   branches++;
   for(int v:ids){
      push(v);path.push_back(v);
      if(nodes>=budget){open++;if(emitOpen)record('O',path);}
      else{State t=s;add(t,v);visit(t,path);}
      path.pop_back();
   }
   push(0x20000);
 }
};
int main(int argc,char** argv){
 if(argc!=4)return 2;
 State base=initialize(argv[1],argv[2],argv[3]);
 string line;
 while(getline(cin,line)){
   istringstream read(line); string cmd;read>>cmd;if(cmd.empty())continue;
   if(cmd=="id"){
      int h,q;read>>h>>q;
      auto it=find_if(M.begin(),M.end(),[&](const Mark& m){return m.h==h && m.q==q;});
      if(it==M.end())cout<<"missing\n";else cout<<distance(M.begin(),it)<<" "<<it->groups<<"\n";cout.flush();continue;
   }
   long long budget=0;int mode=0,g=-1;
   if(cmd=="run")read>>budget>>mode;
   if(cmd=="group")read>>g;
   State s=base;vector<int> path;int id;bool bad=false;
   while(read>>id){if(id<0||id>=int(M.size())||!test(s.viable,id)||!signedFits(s,id)){bad=true;break;}add(s,id);path.push_back(id);}
   if(bad){cout<<"invalid\n";cout.flush();continue;}
   if(cmd=="split"||cmd=="group"){
     auto [chosen,ids]=cmd=="split"?choose(s):make_pair(g,domain(s,g,numeric_limits<int>::max()));
     cout<<chosen<<" "<<ids.size();for(int v:ids)cout<<" "<<v;cout<<"\n";
   }else if(cmd=="info"){
      cout<<s.groups<<" "<<s.selected.size();
      for(size_t j=0;j<s.selected.size();j++)cout<<" "<<s.selected[j]<<" "<<s.options[j];cout<<"\n";
   }else if(cmd=="run"){
      Audit a;a.budget=budget;a.trace=mode&2;a.emitOpen=mode&1;
      a.visit(s,path);
      cout<<"R "<<a.nodes<<" "<<a.dead<<" "<<a.branches<<" "<<a.open<<" "<<a.solved<<" "<<hex<<a.hash<<dec<<"\n";
   }else return 2;
   cout.flush();
 }
}

