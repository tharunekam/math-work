#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using V=std::vector<int>;
struct AtomChoice{std::vector<int> cells;int charge;};
// All multisets of 'budget' atoms whose capped charge is at least threshold.
std::vector<AtomChoice> choices(const std::vector<std::array<int,3>>& gain,int budget,int threshold){
 std::vector<AtomChoice> out;V selected,used(gain.size());
 std::vector<int> best(gain.size()+1);for(int i=int(gain.size())-1;i>=0;i--)best[i]=std::max(best[i+1],gain[i][0]);
 std::function<void(int,int,int)> rec=[&](int start,int b,int charge){
  if(charge+b*best[start]<threshold)return;
  if(b==0){out.push_back({selected,charge});return;}
  for(int i=start;i<int(gain.size());i++){int g=used[i]<3?gain[i][used[i]]:0;if(charge+g+(b-1)*best[i]<threshold)continue;selected.push_back(i);used[i]++;rec(i,b-1,charge+g);used[i]--;selected.pop_back();}
 };rec(0,budget,0);return out;
}
int maxcap(const std::vector<std::array<int,3>>&gain,int B){V all;for(auto &a:gain)for(int v:a)all.push_back(v);std::sort(all.rbegin(),all.rend());return std::accumulate(all.begin(),all.begin()+B,0);}
struct Result{int base,linear,capped,conditional;long long ab,ac,pairs;};
Result solve(const V&a,const V&b,const V&c,int target){
 int A=a.size(),B=b.size(),C=c.size(),g=0;V k(A*B*C);
 auto at=[&](int i,int j,int l){return (i*B+j)*C+l;};
 std::vector<std::array<int,3>>ab(A*B),ac(A*C),bc(B*C);
 for(int i=0;i<A;i++)for(int j=0;j<B;j++)for(int l=0;l<C;l++)if(a[i]+b[j]+c[l]<9){int h=(12-a[i]-b[j]-c[l])/4;k[at(i,j,l)]=h;g++;for(int r=0;r<h;r++){ab[i*B+j][r]+=6/h;ac[i*C+l][r]+=6/h;bc[j*C+l][r]+=6/h;}}
 auto mx=[](const auto&v){int m=0;for(auto &a:v)m=std::max(m,a[0]);return m;};
 int old=g-(5*mx(ab)+2*mx(ac)+6*mx(bc)+12)/6;
 int qa=maxcap(ab,5),qb=maxcap(ac,2),qc=maxcap(bc,6),cap=g-(qa+qb+qc+12)/6;
 if(cap>=target)return {g,old,cap,cap,0,0,0};
 // For any configuration violating target, loss >= g-target+1. Its charge is >= 6*loss.
 int chargeThreshold=6*(g-target+1)-12;
 auto ca=choices(ab,5,chargeThreshold-qb-qc),cb=choices(ac,2,chargeThreshold-qa-qc);
 long long pairs=0;int worst=0;V x(A*B),y(A*C);
 for(auto &u:ca){std::fill(x.begin(),x.end(),0);for(int z:u.cells)x[z]++;for(auto &v:cb){if(u.charge+v.charge+qc<chargeThreshold)continue;pairs++;std::fill(y.begin(),y.end(),0);for(int z:v.cells)y[z]++;
   int lost=0;std::array<int,7>dp{};
   // Exact maximum additional loss for BC atoms; 2 full atoms can destroy at most 2 extra cells.
   for(int j=0;j<B;j++)for(int l=0;l<C;l++){
    int cnt[4]{};for(int i=0;i<A;i++){int h=k[at(i,j,l)];if(!h)continue;int r=h-x[i*B+j]-y[i*C+l];if(r<=0)lost++;else cnt[r]++;}
    int gain[4]={0,cnt[1],cnt[1]+cnt[2],cnt[1]+cnt[2]+cnt[3]};
    for(int budget=6;budget>=1;budget--)for(int n=1;n<=std::min(3,budget);n++)dp[budget]=std::max(dp[budget],dp[budget-n]+gain[n]);
   }
   worst=std::max(worst,lost+dp[6]+2);
 }}
 int certified=std::min(target,g-worst);return {g,old,cap,certified,(long long)ca.size(),(long long)cb.size(),pairs};
}
int main(){std::ifstream f("near.tsv");int prior,cap,mask,n=0;while(f>>prior>>cap>>mask){V a(6),b(10),c(12);for(auto*v:{&a,&b,&c})for(int &x:*v)f>>x;assert(f);auto r=solve(a,b,c,204);assert(r.linear==prior&&r.capped==cap);std::cout<<"case "<<n++<<" base "<<r.base<<" old "<<r.linear<<" capped "<<r.capped<<" certified "<<r.conditional<<" AB "<<r.ab<<" AC "<<r.ac<<" pairs "<<r.pairs<<std::endl;assert(r.conditional>=204);}assert(n==5);}
