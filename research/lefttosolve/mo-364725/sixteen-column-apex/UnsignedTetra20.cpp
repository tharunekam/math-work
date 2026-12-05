// Enumerate all binary tetrahedral cycles of weight 20 by fixing two apex vertices.
// Subset masks R select old tetrahedra, G selects the link over the second apex,
// and H is the triangle boundary of R. The first apex cones the boundary of R + y*G.
#include <algorithm>
#include <array>
#include <numeric>
#include <stdexcept>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;using B=uint64_t;
long long cb(int n,int k){if(k<0||k>n)return 0;long long p=1;for(int i=1;i<=k;i++)p=p*(n-i+1)/i;return p;}
struct Runner {
 array<unsigned,128> eidx{};vector<unsigned> tetra,triangles;vector<uint32_t> sided;
 array<vector<pair<int,bool>>,256> boundary8;
 unsigned long long tried[6]{}, eligible[6]{}, unsignedCount[6]{};
 Runner(){
  int n=0;for(unsigned f=0;f<128;f++)if(popcount(f)==2)eidx[f]=n++;
  for(unsigned m=0;m<128;m++){
   if(popcount(m)==4)tetra.push_back(m);
   if(popcount(m)==3){triangles.push_back(m);unsigned a=0;for(unsigned p=m;p;p&=p-1)a|=1u<<eidx[m^(p&-p)];sided.push_back(a);}
  }
  array<int,256> tri8{};n=0;for(unsigned t=0;t<256;t++)if(popcount(t)==3)tri8[t]=n++;
  for(unsigned t=0;t<256;t++)if(popcount(t)==4){int j=0;for(unsigned p=t;p;p&=p-1,j++)boundary8[t].push_back({tri8[t^(p&-p)],!(j&1)});}
 }
 bool signs(const vector<unsigned>& Q){
  array<unsigned,56> rows{},pos{};vector<int> active;
  for(int j=0;j<int(Q.size());j++)for(auto [r,plus]:boundary8[Q[j]]){
    if(!rows[r])active.push_back(r);rows[r]|=1u<<j;if(plus)pos[r]|=1u<<j;
  }
  array<unsigned,12> cms{};unsigned rem=(1u<<Q.size())-1,sign=0;int c=0;
  while(rem){
   unsigned reach=rem&-rem,prev=0;
   while(reach!=prev){prev=reach;for(auto z:active)if(popcount(rows[z])==2&&(reach&rows[z])&&(rows[z]&~reach)){
    unsigned e=rows[z],a=e&reach,b=e&~reach;
    if(1^bool(a&pos[z])^bool(b&pos[z])^bool(a&sign)) sign|=b;
    reach|=b;
   }}
   cms[c++]=reach;rem^=reach;
  }
  for(auto z:active)if(popcount(rows[z])==2&&popcount((sign^pos[z])&rows[z])!=1)return false;
  auto works=[&](unsigned s){for(auto i:active)if(abs(popcount(rows[i])-2*popcount((s^pos[i])&rows[i]))>1)return false;return true;};
  if(works(sign))return true;
  for(int m=1;m<(1<<(c-1));m++){unsigned s=sign;for(unsigned p=m;p;p&=p-1)s^=cms[countr_zero(p)+1];if(works(s))return true;}
  return false;
 }
 void split(int r,B R,B H,int g,int k,int d){
  vector<int> inner,outer;for(int i=0;i<35;i++)((H>>i)&1?inner:outer).push_back(i);
  B G=0;
  auto grab=[&](auto self,const vector<int>&from,int i,int left,uint32_t edge,auto&& done)->void{
   if(!left){done(edge);return;}
   for(int j=i;j<=int(from.size())-left;j++){int t=from[j];G^=B(1)<<t;self(self,from,j+1,left-1,edge^sided[t],done);G^=B(1)<<t;}
  };
  grab(grab,inner,0,g-k,0,[&](uint32_t e1){grab(grab,outer,0,k,e1,[&](uint32_t e){
    tried[r]++;if(popcount(e)!=d)return;
    vector<unsigned> Q;for(B p=R;p;p&=p-1)Q.push_back(tetra[countr_zero(p)]);
    for(B p=G;p;p&=p-1)Q.push_back(128u|triangles[countr_zero(p)]);
    eligible[r]++;if(signs(Q))return;unsignedCount[r]++;
    cout<<"unsigned 20 "<<Q.size();for(auto t:Q)cout<<" "<<t;cout<<"\n";
  });});
 }
};
int main(){
 Runner check;vector<int> tetra, triangles;array<int,128> id,Tid;for(unsigned j=0;j<128;j++){if(popcount(j)==3){id[j]=triangles.size();triangles.push_back(j);}if(popcount(j)==4){Tid[j]=tetra.size();tetra.push_back(j);}}
 vector<B> bd;for(auto t:tetra){B z=0;for(int a=t;a;a&=a-1)z|=B(1)<<id[t^(a&-a)];bd.push_back(z);}
 array<int,7> perm{0,1,2,3,4,5,6};vector<array<int,35>> perms;do{auto& a=perms.emplace_back();for(int i=0;i<35;i++){int y=0;for(unsigned z=tetra[i];z;z&=z-1)y|=1<<perm[countr_zero(z)];a[i]=Tid[y];}}while(next_permutation(perm.begin(),perm.end()));
 unordered_set<B> seen;long long choices=0,classes=0;
 auto rec=[&](auto self,int r,int start,B R,B H)->void{if(!seen.contains(R)){
  classes++;for(const auto& p:perms){B x=0;for(B t=R;t;t&=t-1)x|=B(1)<<p[countr_zero(t)];seen.insert(x);}
  int h=popcount(H);long long by=0;
  for(int g=r;g<=11-r;g++)if((r+g)%2==0 && r+g>=5)for(int k=0;k<=g;k++){int d=20-r-h-2*k;if(d<0||d==1||d==2||d>3*g||d+g>20-r-g)continue;auto choices=cb(h,g-k)*cb(35-h,k);by+=choices;if(choices)check.split(r,R,H,g,k,d);}
  choices+=by;
 }
 if(r<5)for(int i=start;i<35;i++)self(self,r+1,i+1,R|(B(1)<<i),H^bd[i]);
 };rec(rec,0,0,0,0);cerr<<"families "<<classes<<" expected "<<choices<<"\n";unsigned long long total=0;for(int r=0;r<6;r++){cerr<<r<<" "<<check.tried[r]<<" "<<check.eligible[r]<<" "<<check.unsignedCount[r]<<"\n";total+=check.tried[r];}if(total!=static_cast<unsigned long long>(choices))return 3;
}