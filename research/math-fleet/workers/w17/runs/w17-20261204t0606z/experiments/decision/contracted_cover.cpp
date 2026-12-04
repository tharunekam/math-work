// Exact bounded-half interval cover of balanced contracted Petersen weightings.
// All variable bounds represent real intervals. Arithmetic uses integral endpoints.
// Parameters: minimum C5-deletion mass (percent), ordered energy target (1/100000), node budget.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using I = int64_t;
constexpr I D=10*(1<<14), K=D/5;
constexpr int N[9]={84,88,137,38,259,328,163,324,176};
std::vector<int> B;
constexpr int all=511;
using Vec=std::array<I,6>;
struct Aff{Vec a{}; I b=0;};
struct Box{Vec lo{},hi{};};
std::array<Aff,9> w;
std::vector<Aff> constraints;
I nodes=0,leaves=0,infeasible=0,unresolved=0,budget,bound,farPercent;
std::array<int,512> ord;
int lowbit(int x){return __builtin_ctz((unsigned)x);}
Aff plus(Aff a,Aff b,I c=1){a.b+=c*b.b;for(int j=0;j<6;j++)a.a[j]+=c*b.a[j];return a;}
Aff var(int j){Aff a;a.a[j]=1;return a;}
Aff cn(I t){Aff a;a.b=t;return a;}
I minimum(const Aff &a,const Box &b){I val=a.b;for(int j=0;j<6;j++)val+=a.a[j]*(a.a[j]>=0?b.lo[j]:b.hi[j]);return val;}
I ceilDiv(I a,I b){return a>=0?(a+b-1)/b:a/b;}
I floorDiv(I a,I b){return a>=0?a/b:-ceilDiv(-a,b);}
bool tighten(Box &b){
 for(int pass=0;pass<6;pass++){bool changed=false;
  for(auto &t:constraints){
   auto min=minimum(t,b);if(min>0)return false;
   for(int j=0;j<6;j++){
    auto c=t.a[j];if(!c)continue;
    if(c>0){auto hi=std::min(b.hi[j],b.lo[j]+ceilDiv(-min,c));changed|=(hi!=b.hi[j]);b.hi[j]=hi;}
    else {auto lo=std::max(b.lo[j],b.hi[j]-ceilDiv(-min,-c));changed|=(lo!=b.lo[j]);b.lo[j]=lo;}
   }
  }
  if(!changed)break;
 }
 return true;
}
bool covered(const Box &b){
 I cap[9],sum=0;
 for(int i=0;i<9;i++){cap[i]=minimum(w[i],b);sum+=cap[i];}
 if(sum<D/2)return false;
 I m[512]={},e[512]={};
 for(int i=1;i<=all;i++){int v=lowbit(i),r=i&(i-1);m[i]=cap[v]+m[r];e[i]=e[r]+2*cap[v]*m[r&N[v]];}
 for(int i:ord){
  I rem=D/2-m[i];if(rem<0 || 100000*e[i]>bound*D*D)continue;
  for(int vs=all^i;vs;vs&=vs-1){int v=lowbit(vs);if(rem>cap[v])continue;
   if(100000*(e[i]+2*rem*m[i&N[v]])<=bound*D*D)return true;
  }
 }
 return false;
}
bool rec(Box b){
 if(++nodes>budget)return false;
 if(!tighten(b)){infeasible++;return true;}
 if(covered(b)){leaves++;return true;}
 int k=0;for(int j=1;j<6;j++)if(b.hi[j]-b.lo[j]>b.hi[k]-b.lo[k])k=j;
 if(b.hi[k]-b.lo[k]<=1){
  unresolved++;if(unresolved==1){std::cout<<"unresolved real box";for(int j=0;j<6;j++)std::cout<<' '<<b.lo[j]<<'/'<<b.hi[j];std::cout<<'\n';}
  return false;
 }
 I mid=(b.lo[k]+b.hi[k])/2;Box left=b;left.hi[k]=mid;b.lo[k]=mid;
 return rec(left)&&rec(b);
}
bool hom5(int S, int assigned, std::array<int,9>&color){
 if(assigned==S)return true;
 int u=lowbit(S^assigned);
 for(int k=0;k<5;k++){
  bool ok=true;
  for(int vs=assigned&N[u];vs;vs&=vs-1){auto d=(color[lowbit(vs)]-k+5)%5;if(d!=1&&d!=4){ok=false;break;}}
  if(ok){color[u]=k;if(hom5(S,assigned|(1<<u),color))return true;}
 }return false;
}
int main(int argc,char**argv){
 farPercent=argc>1?std::atoll(argv[1]):4;bound=argc>2?std::atoll(argv[2]):3999;budget=argc>3?std::atoll(argv[3]):1000000;
 std::array<int,9>colors{};
 std::array<bool,512> maps{};
 for(int s=0;s<=all;s++)maps[s]=hom5(s,0,colors);
 for(int s=0;s<=all;s++){
  if(!maps[s])continue;
  bool maximal=true;for(int vs=all^s;vs;vs&=vs-1)if(maps[s|(vs&-vs)])maximal=false;
  if(maximal)B.push_back(s);
 }
 std::cout<<"maximal C5-homomorphic masks";for(int m:B)std::cout<<' '<<m;std::cout<<'\n';
 auto a=var(0),u=plus(cn(K),a,-1),x0=var(1),x1=var(2),y0=var(3),y1=var(4),h=var(5);
 w={a,u,x0,x1,y0,a,h,u,y1};
 Aff noncell{};for(int j=1;j<6;j++)noncell=plus(noncell,var(j));
 constraints={plus(noncell,cn(-3*K)),plus(cn(3*K),noncell,-1)};
 if(argc>4){int j=std::atoi(argv[4]);if(j!=3&&j!=4)return 3;I t=argc>5?std::atoll(argv[5]):10;constraints.push_back(plus(cn(t*D),var(j),-100));}
 for(int j:{2,3,4})constraints.push_back(plus(var(j),x0,-1));
 for(int s=1;s<=all;s++){
  bool independent=true;Aff mass{};
  for(int vs=s;vs;vs&=vs-1){int v=lowbit(vs);mass=plus(mass,w[v]);if(s&N[v])independent=false;}
  if(independent)constraints.push_back(plus(mass,cn(-2*K)));
 }
 for(int b:B){Aff t=cn(farPercent*D);for(int vs=all^b;vs;vs&=vs-1)t=plus(t,w[lowbit(vs)],-100);constraints.push_back(t);}
 for(int s=0;s<=all;s++)ord[s]=s;
 std::sort(ord.begin(),ord.end(),[](int a,int b){return __builtin_popcount((unsigned)a)>__builtin_popcount((unsigned)b);});
 Box b;b.hi.fill(K);b.hi[5]=2*K;b.lo[0]=K/2;
 bool pass=rec(b);
 std::cout<<"D "<<D<<" min C5 deletion "<<farPercent<<"/100 bound "<<bound<<"/100000 nodes "<<nodes<<" feasible leaves "<<leaves<<" infeasible leaves "<<infeasible<<" unresolved "<<unresolved<<" certified "<<pass<<'\n';
 return pass?0:1;
}
