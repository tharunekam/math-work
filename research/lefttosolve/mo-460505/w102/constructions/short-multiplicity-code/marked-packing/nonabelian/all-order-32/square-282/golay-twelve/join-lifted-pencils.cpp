#include <algorithm>
#include "ternary-lift.hpp"
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using B=uint32_t;
int plus3(int x,int y){int r=0;for(int w:{1,3,9})r+=w*((x/w+y/w)%3);return r;}
int minus3(int x){return plus3(x,x);} int ray(int x){return min(x,minus3(x));}
int pop(B x){return __builtin_popcount(x);}
struct Set {int m,slot; B points; std::array<Equation,2> equations;};
struct Search {
 int medium,cl,lab[9];B T;array<B,7>A;array<B,5>F;array<B,3>pairs,remaining;B common;
 array<vector<Set>,30> opts;array<B,30> chosen{};array<B,9> lightUsed{};vector<B> required;uint64_t nodes=0,budget=1000000;bool cut=false,positive=false;vector<B> secants;
 
 std::array<int,9> originals{27,81,243,363,398,440,427,313,133};
 int index[27];TernarySystem sys;bool rootOK=true;uint64_t linearReject=0;
 static int coord(int x,int j){return x/(j==0?1:j==1?3:9)%3;}
 static std::vector<int> members(B b){std::vector<int> p; for(int x=0;x<27;x++)if(b>>x&1)p.push_back(x);return p;}
 Equation eq(B b,int neighbour,std::array<int,3> f) const{
    const auto p=members(b);int sign=0;
    if(neighbour){int d=p.size()==2?plus3(p[1],minus3(p[0])):plus3(plus3(p[0],p[1]),p[2]);assert(d==neighbour/27||d==minus3(neighbour/27));sign=d==neighbour/27?1:-1;}
    Equation row;int rhs=0;
    for(int j=0;j<3;j++){rhs+=f[j]*sign*coord(neighbour,j);for(size_t k=0;k<p.size();k++)row.put(3*index[p[k]]+j, f[j]*(p.size()==2&&k==0?-1:1));}
    row.put(69,rhs);return row;
 }
 std::array<Equation,2> equations(int m,B b,int n)const{
    std::array<Equation,2> rows;int i=0;
    if(m==3){rows[0]=eq(b,n,{1,-1,0});rows[1]=eq(b,n,{1,0,-1});}
    else for(int j=0;j<3;j++)if(j!=m){std::array<int,3> f{};f[j]=1;rows[i++]=eq(b,n,f);}
    return rows;
 }
 void base(){int k=0;for(int x=0;x<27;x++)if(T>>x&1)index[x]=k++;assert(k==23);
    auto require=[&](int m,B b,int n){for(auto r:equations(m,b,n))if(!sys.insert(r))rootOK=false;};
    for(B b:A)require(3,b,0);
    require(3,common,medium);
    for(B b:F)for(int j=0;j<3;j++){std::array<int,3> f{};f[j]=1;if(!sys.insert(eq(b,medium,f)))rootOK=false;}
    for(int m=0;m<3;m++)require(m,pairs[m],medium);
 }
 void build(){base();
  required.insert(required.end(),A.begin(),A.end());required.insert(required.end(),F.begin(),F.end());required.push_back(common);required.insert(required.end(),pairs.begin(),pairs.end());
  for(int m=0;m<3;m++){remaining[m]=T^pairs[m];for(int s=0;s<10;s++){
    vector<B> v;
    for(int x=0;x<27;x++)if(remaining[m]>>x&1)for(int y=x+1;y<27;y++)if(remaining[m]>>y&1){B b=(1u<<x)|(1u<<y);int d=ray(plus3(y,minus3(x)));
      if(s==0){int z=minus3(plus3(x,y));if(z<y||!(remaining[m]>>z&1))continue;b|=1u<<z;}else if(d!=lab[s-1])continue;
      bool ok=true;for(B b2:required)if(pop(b&b2)>1){ok=false;break;}
      if(ok)opts[m*10+s].push_back({m,s,b,equations(m,b,s?originals[s-1]:0)});
    }
  }}
 }
 bool legal(const Set& o){if((remaining[o.m]&o.points)!=o.points)return false;if(o.slot&&(lightUsed[o.slot-1]&o.points))return false;
  for(B p:secants)if(pop(o.points&p)>1)return false;for(const auto& e:o.equations)if(!sys.possible(e))return false;return true;}
 using Pencil=std::array<const Set*,10>; std::array<std::vector<Pencil>,3> candidates; Pencil current{}; uint64_t complete=0, infeasible=0;
 void pencil(int selected,int depth,bool trace){
  if(depth==10){complete++;candidates[selected].push_back(current);if(trace){for(int i=10*selected;i<10*selected+10;i++)cout<<chosen[i]<<' ';cout<<'\n';}return;}
  int best=100000;vector<const Set*> choices;
  for(int s=10*selected;s<10*selected+10;s++)if(!chosen[s]){vector<const Set*> cur;for(const auto& opt:opts[s])if(legal(opt)){cur.push_back(&opt);if((int)cur.size()>=best)break;}if(cur.empty())return;if((int)cur.size()<best){best=cur.size();choices=move(cur);}}
  for(auto* o:choices){int rk=sys.stack.size();if(!sys.insert(o->equations[0])||!sys.insert(o->equations[1])){sys.restore(rk);infeasible++;continue;}
   int id=o->m*10+o->slot;current[o->slot]=o;chosen[id]=o->points;remaining[o->m]^=o->points;pencil(selected,depth+1,trace);remaining[o->m]^=o->points;chosen[id]=0;sys.restore(rk);
  }
 }

 bool compatible(const Pencil&a,const Pencil&b){
  for(int j=1;j<10;j++)if(a[j]->points&b[j]->points)return false;
  for(auto x:a)for(auto y:b)if(pop(x->points&y->points)>1)return false;
  return true;
 }
 bool insert(const Pencil& p){for(auto o:p)for(auto&eq:o->equations)if(!sys.insert(eq))return false;return true;}
 uint64_t firstPairs=0,compatiblePairs=0,consistentPairs=0,thirdCandidates=0,geom3=0,linear3=0;
 void run(){for(int m=0;m<3;m++)pencil(m,0,false);
  std::array<int,3> ord{0,1,2};sort(ord.begin(),ord.end(),[&](int a,int b){return candidates[a].size()<candidates[b].size();});
  for(auto &a:candidates[ord[0]]){int s=sys.stack.size();assert(insert(a));
    for(auto &b:candidates[ord[1]]){firstPairs++;if(!compatible(a,b))continue;compatiblePairs++;int t=sys.stack.size();
      if(insert(b)){consistentPairs++;for(auto &c:candidates[ord[2]]){thirdCandidates++;
        if(!compatible(a,c)||!compatible(b,c))continue;geom3++;int q=sys.stack.size();
        if(insert(c)){linear3++;if(linear3==1){std::array<Pencil,3> out;out[ord[0]]=a;out[ord[1]]=b;out[ord[2]]=c;
          for(auto &d:out)for(auto e:d)std::cerr<<e->points<<' ';std::cerr<<'\n';}}
        sys.restore(q);}}
      sys.restore(t);}
    sys.restore(s);}
 }
};
int main(int argc,char**argv){int n=0,lo=atoi(argv[1]),hi=atoi(argv[2]),perm=atoi(argv[3]);while(true){Search q;if(!(cin>>q.medium>>q.cl>>q.T))break;for(auto&x:q.A)cin>>x;for(auto&x:q.F)cin>>x;cin>>q.common;for(auto&x:q.pairs)cin>>x;for(auto&x:q.lab)cin>>x;if(n<lo||n>=hi){n++;continue;}
 array<int,3> ord{0,1,2};for(int j=0;j<perm;j++)next_permutation(ord.begin(),ord.end());auto old=q.pairs;for(int j=0;j<3;j++)q.pairs[j]=old[ord[j]];q.build();if(q.rootOK)q.run();
 cout<<n++<<' '<<q.medium<<' '<<q.cl<<' '<<perm;
 for(auto &c:q.candidates)cout<<' '<<c.size();cout<<' '<<q.firstPairs<<' '<<q.compatiblePairs<<' '<<q.consistentPairs<<' '<<q.thirdCandidates<<' '<<q.geom3<<' '<<q.linear3<<endl;
 }}
