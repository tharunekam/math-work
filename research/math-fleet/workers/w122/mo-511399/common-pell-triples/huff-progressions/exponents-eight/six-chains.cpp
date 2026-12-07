#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using E=array<int,2>;
bool both(const E& p,int a,int c){
 a=abs(a);c=abs(c);
 if(a&&c)return p[0]+a==p[1]+c;
 if(a)return p[1]>=p[0]+a;
 if(c)return p[0]>=p[1]+c;
 return true;
}
struct LessRatio{bool operator()(E a,E b)const{return a[0]*b[1]<b[0]*a[1];}};
vector<E> valuations(int g){
 vector<E> r;for(int h=g;h<=2*g;h++){r.push_back({g,h});if(h!=g)r.push_back({h,g});}return r;
}

using W=array<int,4>;
using Pair=array<long long,2>;
long long cross(Pair r,Pair s){return r[0]*s[1]-r[1]*s[0];}
bool convexMay(const W& a,const W& b,const W& c,E lo,E hi){
 auto eval=[](const W& x,const W& y,E z)->Pair{return {(y[0]-x[0])*z[1]+(y[1]-x[1])*z[0],(y[2]-x[2])*z[1]+(y[3]-x[3])*z[0]};};
 auto ab=eval(a,b,lo),bc=eval(b,c,lo),ab2=eval(a,b,hi),bc2=eval(b,c,hi);
 long long A=cross(ab,bc),C=cross(ab2,bc2),B=cross(ab,bc2)+cross(ab2,bc);
 return A>0 || C>0 || (B>0 && B*B>4*A*C);
}
set<array<W,6>> chains;
int convexBound(const vector<W>& pool,E z,E lo,E hi){
 struct Pt{int s,v; W w;};vector<Pt> p;
 for(auto w:pool){auto[a,b,c,d]=w;int r=a*z[1]+b*z[0],s=c*z[1]+d*z[0];if(r>0&&s>0)p.push_back({s,r-s,w});}
 sort(p.begin(),p.end(),[](const Pt& a,const Pt& b){return a.s<b.s;});
 int n=p.size(),best=min(1,n);vector<vector<int>> d(n,vector<int>(n));
 for(int k=0;k<n;k++)for(int j=0;j<k;j++)if(p[j].s<p[k].s&&p[j].v<p[k].v){
  d[j][k]=2;
  for(int i=0;i<j;i++)if(d[i][j]&&convexMay(p[i].w,p[j].w,p[k].w,lo,hi))d[j][k]=max(d[j][k],d[i][j]+1);
  best=max(best,d[j][k]);
 }
 if(best>=6){
  array<int,6> idx;
  auto dfs=[&](auto&& self,int len)->void{
   if(len==6){array<W,6> x;for(int i=0;i<6;i++)x[i]=p[idx[5-i]].w;chains.insert(x);return;}
   int k=idx[len-2],j=idx[len-1];for(int i=0;i<j;i++)if(d[i][j]>=7-len&&convexMay(p[i].w,p[j].w,p[k].w,lo,hi)){idx[len]=i;self(self,len+1);}
  };
  for(int k=0;k<n;k++)for(int j=0;j<k;j++)if(d[j][k]>=6){idx[0]=k;idx[1]=j;dfs(dfs,2);}
 }
 return best;
}

int main(int ac,char**av){
 int A=stoi(av[1]),B=stoi(av[2]);assert(A>0&&B>0);
 set<E,LessRatio> cut{{1,1}};
 for(int i=2;i<=4*A;i++)for(int j=1;j<=4*B&&j<i;j++)if(gcd(i,j)==1)cut.insert({i,j});
 vector<E> endpoints(cut.begin(),cut.end());vector<E> th;E last={0,0};
 for(auto c:cut){if(last[0])th.push_back({last[0]+c[0],last[1]+c[1]});last=c;}
 th.push_back({last[0]+last[1],last[1]});
 long long counts[32]={};int maxChain=0;vector<array<int,7>> best;
 for(E P:valuations(A))for(E Q:valuations(B)){
  if(P[0]==P[1]&&Q[0]==Q[1])continue;
  vector<array<int,4>> L;
  for(int a=-A;a<=A;a++)for(int b=-B;b<=B;b++)for(int c=-A;c<=A;c++)for(int d=-B;d<=B;d++){
   if((a-P[0])%2||(b-Q[0])%2||(c-P[1])%2||(d-Q[1])%2)continue;
   if(both(P,a,c)&&both(Q,b,d))L.push_back({a,b,c,d});}
  for(size_t tid=0;tid<th.size();tid++){E z=th[tid];
   vector<E> xy;for(auto [a,b,c,d]:L){const int r=a*z[1]+b*z[0],s=c*z[1]+d*z[0];if(r>0&&s>0)xy.push_back({s,r-s});}
   sort(xy.begin(),xy.end(),[](E a,E b){return a[0]!=b[0]?a[0]<b[0]:a[1]>b[1];});
   vector<int> ends;for(auto a:xy){auto i=lower_bound(ends.begin(),ends.end(),a[1]);if(i==ends.end())ends.push_back(a[1]);else *i=a[1];}
   int n=ends.size();assert(n<32);if(n>=6){E lo=endpoints[tid],hi=tid+1<endpoints.size()?endpoints[tid+1]:E{1,0};n=convexBound(L,z,lo,hi);}counts[n]++;maxChain=max(maxChain,n);
   if(n>=6)best.push_back({P[0],P[1],Q[0],Q[1],z[0],z[1],n});
  }
 }
 cout<<A<<" "<<B<<" "<<maxChain<<" "<<best.size();for(int i=0;i<=maxChain;i++)cout<<" "<<counts[i];cout<<"\n";
 if(ac>3)for(auto ch:chains){for(auto w:ch)for(int v:w)cout<<v<<" ";cout<<"\n";}
}
