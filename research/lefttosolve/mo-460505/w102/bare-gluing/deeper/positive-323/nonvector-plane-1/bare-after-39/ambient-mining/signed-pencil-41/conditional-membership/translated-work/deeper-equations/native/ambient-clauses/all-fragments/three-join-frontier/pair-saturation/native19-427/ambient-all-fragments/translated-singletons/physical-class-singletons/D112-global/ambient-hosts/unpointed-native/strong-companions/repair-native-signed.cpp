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
vector<array<unsigned,N>> allowed;
vector<unsigned> fullOptions;
unsigned optionsFor(const State& s,int i){
 unsigned a=fullOptions[i];
 for(int x:M[i].pos)a&=allowed[i][x];
 for(int x:s.shorts)a&=allowed[i][x];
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
mt19937 rng;
int sample(int n){return uniform_int_distribution<int>(0,n-1)(rng);}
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
U coverage(const vector<int>& a){U g=0;for(int id:a)g|=M[id].groups;return g;}
int overlap(const Field& a,const Field& b){int n=0;for(int i=0;i<words;i++)n+=popcount(a[i]&b[i]);return n;}
void writeBest(const string& out,int source,int iter,const State& s){
 ofstream f(out);f<<source<<' '<<iter<<' '<<score(s.groups)<<'\n';
 for(int i:s.selected)f<<M[i].h<<' '<<M[i].q<<'\n';
}
int main(int argc,char **argv){
 if(argc!=8)return 2;
 const bool blend=argc>=7 && string(argv[6])=="blend";
 const bool eject=argc>=7 && (string(argv[6])=="eject" || blend);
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
 ifstream companion(argv[7]);
 int nf;companion>>nf;vector<vector<int>> blockedBy(nf);
 for(int f=0;f<nf;f++){int key,k;companion>>key>>k;blockedBy[f].resize(k);for(int& x:blockedBy[f])companion>>x;}
 int priorf;companion>>priorf;
 for(int k=0;k<priorf;k++){int id;companion>>id;for(int x:blockedBy[id]){if(base.present[x])return 12;remove(base.viable,rowsShort[x]);}}
 allowed.resize(nm);fullOptions.resize(nm);int countNative;companion>>countNative;
 for(int k=0;k<countNative;k++){
   int id,h,q,nt;companion>>id>>h>>q>>nt;
   if(M[id].h!=h||M[id].q!=q||nt>31)return 13;
   fullOptions[id]=(1U<<nt)-1;allowed[id].fill(fullOptions[id]);
   for(int o=0;o<nt;o++)for(int r=0;r<3;r++){
     int f;companion>>f;for(int x:blockedBy[f])allowed[id][x]&=~(1U<<o);
   }
 }
 if(!companion)return 14;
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
 rules>>n;set<int> fixed;for(int j=0,i;j<n;j++){rules>>i;fixed.insert(i);if(!test(base.viable,i)||!signedFits(base,i))return 4;add(base,i);}
 for(int i=0;i<nm;i++)if(test(base.viable,i)&&!signedFits(base,i))clear(base.viable,i);
 array<vector<int>,G> unpointed;
 for(int id=0;id<nm;++id)if(test(base.viable,id)){
   for(U bits=M[id].groups;bits;bits&=bits-1)unpointed[countr_zero(bits)].push_back(id);
 }
 State bestState=base;
 int sources;rules>>sources;vector<vector<int>> elite(sources),walk;int best=0;
 for(int s=0;s<sources;s++){
   rules>>n;elite[s].resize(n);State current=base;
   for(int& i:elite[s]){rules>>i;if(fixed.count(i))continue;if(!test(current.viable,i)||!signedFits(current,i))return 5;add(current,i);}
   if(int sc=score(current.groups);sc>best){best=sc;bestState=current;writeBest(out,s,0,current);}
 }
 if(!in||!rules)return 6;
 const bool collect=argc>=7 && string(argv[6])=="collect";
 if(argc>=7 && (string(argv[6])=="polish" || collect)) {
   int threshold=collect?best-1:best;
   set<vector<int>> seen;ofstream ties;if(collect)ties.open(out+".rosters");
   long long total=0,trials=0;
   int maxDrop=5;
   auto improve=[&](auto&& self,State s)->bool{
     ++total;if(total>rounds)return false;
     if(score(s.groups)>threshold){
       if(score(s.groups)>best){best=score(s.groups);bestState=s;writeBest(out,-1,total,s);cerr<<"polish node "<<total<<" score "<<best<<'\n';if(!collect){threshold=best;return true;}}
       if(collect){auto ids=s.selected;sort(ids.begin(),ids.end());if(seen.insert(ids).second){for(int i:ids)ties<<i<<' ';ties<<'\n';}}
     }
     int minCount=nm+1,g=-1,extra=0;
     for(int h=0;h<G;h++)if(!(s.groups&(U(1)<<h))){
       int c=overlap(s.viable,groupRows[h]);if(c){++extra;if(c<minCount){minCount=c;g=h;}}
     }
     if(extra==0 || score(s.groups)+extra<=threshold)return false;
     vector<int> candidates;
     for(int k=0;k<words;++k)for(U u=s.viable[k]&groupRows[g][k];u;u&=u-1)candidates.push_back(64*k+countr_zero(u));
     shuffle(candidates.begin(),candidates.end(),rng);
     for(int i:candidates){if(!signedFits(s,i))continue;State t=s;add(t,i);if(self(self,t))return true;if(total>rounds)return false;}
     for(int k=0;k<words;k++)s.viable[k]&=~groupRows[g][k];
     return self(self,s);
   };
   bool changed=true;
   while(changed && total<rounds){
     changed=false;
     vector<vector<int>> centres;
     for(auto& v:elite)if(score(coverage(v))==best)centres.push_back(v);
     if(centres.empty())centres.push_back(bestState.selected);
     for(int d=0;d<=maxDrop && !changed && total<rounds;d++)for(auto centre:centres){
       centre.erase(remove_if(centre.begin(),centre.end(),[&](int i){return fixed.count(i);}),centre.end());
       shuffle(centre.begin(),centre.end(),rng);
       auto choose=[&](auto&& self,int pos,int left,State s)->bool{
         if(total>rounds)return false;
         if(int(centre.size())-pos<left)return false;
         if(pos==int(centre.size())){++trials;return improve(improve,s);}
         int i=centre[pos];
         if(left && self(self,pos+1,left-1,s))return true;
         add(s,i);
         return self(self,pos+1,left,s);
       };
       changed=choose(choose,0,d,base);
       if(changed||total>rounds)break;
     }
   }
   cout<<"polish best "<<best<<" nodes "<<total<<" centres/subsets "<<trials<<'\n';return 0;
 }
 walk=elite;
 for(int iter=1;iter<=rounds;iter++){
   int src=(iter-1)%sources;
   State s=base;vector<int> keep=(sample(4)?walk[src]:elite[src]);shuffle(keep.begin(),keep.end(),rng);
   int cut=1+sample(5);if(sample(6)==0)cut+=3+sample(8);
   if(eject && iter%3!=0) {
     U prior=coverage(keep);
     vector<int> holes;
     for(int g=0;g<G;++g)if(!(prior&(U(1)<<g)) && !unpointed[g].empty())holes.push_back(g);
     if(!holes.empty()) {
       int g=holes[sample(holes.size())];
       auto& options=unpointed[g];
       int bestLoss=100000, candidate=-1,countTies=0;
       int tested=min<int>(options.size(),40+sample(125));
       for(int r=0;r<tested;++r) {
         int off=r+sample(options.size()-r);swap(options[r],options[off]);int i=options[r],loss=0;
         for(int j:keep)if(!fixed.count(j)&& !test(compatible[i],j))loss+=score(M[j].groups);
         if(loss<bestLoss){bestLoss=loss;candidate=i;countTies=1;}
         else if(loss==bestLoss && sample(++countTies)==0)candidate=i;
       }
       add(s,candidate);
     }
     int more=sample(5)?0:sample(3);
     for(int id:keep)if(!fixed.count(id)&&test(s.viable,id)&&signedFits(s,id)){
       if(more>0){--more;continue;}add(s,id);
     }
   } else {
     for(int id:keep){if(fixed.count(id))continue;if(cut>0){--cut;continue;}if(!test(s.viable,id)||!signedFits(s,id))return 7;add(s,id);}
   }
   const int style=sample(4);
   const int sharedBonus=blend?1+sample(20):0;
   while(true){
     array<int,G> cnt{};int lo=nm+1;
     for(int g=0;g<G;g++)if(!(s.groups&(U(1)<<g))){
        cnt[g]=overlap(s.viable,groupRows[g]);if(cnt[g])lo=min(lo,cnt[g]);
     }
     if(lo==nm+1)break;
     int slack=sample(5)?sample(5):sample(32),ng=0,g=-1;
     for(int j=0;j<G;j++)if(cnt[j] && cnt[j]<=lo+slack && sample(++ng)==0)g=j;
     vector<int> cand;
     for(int w=0;w<words;w++)for(U b=s.viable[w]&groupRows[g][w];b;b&=b-1)cand.push_back(64*w+countr_zero(b));
     int i=cand[sample(cand.size())];
     if(style && cand.size()>1){
       int ntry= min<int>(cand.size(),style==3?8:3);
       int val=-1;
       for(int t=0;t<ntry;t++){
          int at=t+sample(cand.size()-t);swap(cand[t],cand[at]);
          auto j=cand[t];
          int option=overlap(s.viable,compatible[j])+sample(1+int(cand.size())/3);
          if(blend){int shared=0;for(int v:M[j].pos)shared+=s.present[v];option+=sharedBonus*shared;}
          if(option>val){i=j;val=option;}
       }
     }
     if(!signedFits(s,i)){clear(s.viable,i);continue;}
     add(s,i);
   }
   int v=score(s.groups);
   if(v>=score(coverage(elite[src])))elite[src]=s.selected;
   if(v>=score(coverage(walk[src]))||sample(20)==0)walk[src]=s.selected;else if(sample(5)==0)walk[src]=elite[src];
   if(blend && v==best && iter%10==0){
     // Archive distinct tied optima as new candidate local-search centres.
     auto witness=s.selected;sort(witness.begin(),witness.end());
     U hash=0;for(int i:witness)hash=hash*1000003U+(unsigned)i+1;
     static set<U> ties;
     if(ties.size()<160 && ties.insert(hash).second)writeBest(out+".tie"+to_string(ties.size()),src,iter,s);
   }
   if(v>best){
     best=v;writeBest(out,src,iter,s);cerr<<"round "<<iter<<" coverage "<<v<<'\n';
     for(int j=0;j<sources;j++)if(j!=src && score(coverage(elite[j]))+2<best)elite[j]=s.selected;
   }
 }
 cout<<best<<' '<<rounds<<'\n';
}
