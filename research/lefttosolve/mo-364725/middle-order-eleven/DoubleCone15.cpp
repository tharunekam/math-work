// Enumerate fifteen five-sets with fixed minimal odd boundary, choosing two exterior vertices.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Mask = unsigned;
using Bits = unsigned __int128;
int weight(Bits x) { return popcount(uint64_t(x)) + popcount(uint64_t(x >> 64)); }
int low(Bits x) { return uint64_t(x) ? countr_zero(uint64_t(x)) : 64+countr_zero(uint64_t(x >> 64)); }
struct DoubleCone {
 int n,old,b=15;
 unsigned w,z;
 vector<unsigned> triangles,tetra,tops,R,G;
 vector<Bits> triBoundary,topBoundary;
 vector<int> tf,ff;
 Bits target=0;
 uint64_t base_candidates=0, base_survive=0, tested_splits=0, full=0;
 DoubleCone(int n_,int old_,vector<unsigned> odd):n(n_),old(old_),w(1u<<(n-1)),z(1u<<(n-2)),tf(z,-1),ff(z,-1) {
  if (n<10||n>11||n-2<old) throw invalid_argument("ground");
  for (Mask m=0;m<z;m++) {
   if(popcount(m)==3){tf[m]=triangles.size();triangles.push_back(m);}
   if(popcount(m)==4){ff[m]=tetra.size();tetra.push_back(m);}
   if(popcount(m)==5)tops.push_back(m);
  }
  for(auto t:tetra){Bits bd=0;for(Mask p=t;p;p&=p-1)bd|=Bits(1)<<tf[t^(p&-p)];triBoundary.push_back(bd);}
  for(auto t:tops){Bits bd=0;for(Mask p=t;p;p&=p-1)bd|=Bits(1)<<ff[t^(p&-p)];topBoundary.push_back(bd);}
  for(auto t:odd){if(t>=(1u<<old)||popcount(t)!=4)throw invalid_argument("odd row");target ^= Bits(1)<<ff[t];}
 }
 void check(Bits H,Bits bd,Bits Gb) {
   vector<unsigned> F=R;
   for(auto j:G)F.push_back(z|tetra[j]);
   for(Bits x=bd;x;x&=x-1)F.push_back(z|w|triangles[low(x)]);
   for(Bits x=(H^Gb);x;x&=x-1)F.push_back(w|tetra[low(x)]);
   if(F.size()!=15) throw logic_error("size");
   array<int,12> degree{};
   for(auto t:F)for(unsigned p=t;p;p&=p-1)degree[countr_zero(p)]++;
   for(int i=old;i<n;i++)if(degree[i]<8)return;
   full++;
   cout<<"f";for(auto t:F)cout<<' '<<t;cout<<'\n';
 }
 void select(const vector<int>& from,int i,int needed,auto&& done,Bits db=0,Bits picks=0) {
  if(!needed){done(db,picks);return;}
  for(int j=i;j<=int(from.size())-needed;j++){int t=from[j];G.push_back(t);select(from,j+1,needed-1,done,db^triBoundary[t],picks|(Bits(1)<<t));G.pop_back();}
 }
 void split(Bits H) {
  base_candidates++;
  int h=weight(H),r=R.size(),delta=15-r-h;
  if(delta<4)return;
  base_survive++;
  vector<int> inside,outside;for(int t=0;t<int(tetra.size());t++)((H>>t&1)?inside:outside).push_back(t);
  for(int g=2;g<=7-r;g++)for(int outsideCount=0;outsideCount<=g;outsideCount++){
    int desired=delta-2*outsideCount;
    if(desired<4 || g+desired<8 || 4*g<desired || g-outsideCount>h)continue;
    select(inside,0,g-outsideCount,[&](Bits d1,Bits p1){
     select(outside,0,outsideCount,[&](Bits d2,Bits p2){
       tested_splits++;auto bd=d1^d2;if(weight(bd)==desired)check(H,bd,p1|p2);
     });
    });
  }
 }
 void choose(int left,int start,Bits H) {
  if(weight(H)>15-int(R.size())-4+4*left)return;
  if(!left){split(H);return;}
  for(int t=start;t<=int(tops.size())-left;t++){R.push_back(tops[t]);choose(left-1,t+1,H^topBoundary[t]);R.pop_back();}
 }
 void run(){
  for(int r=0;r<=5;r++)choose(r,0,target);
  cout<<"done n "<<n<<" known "<<old<<" bases "<<base_candidates<<" small "<<base_survive<<" splits "<<tested_splits<<" fillings "<<full<<'\n';
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 2;unsigned t;vector<unsigned> O;while(cin>>t)O.push_back(t);
 DoubleCone(atoi(argv[1]),atoi(argv[2]),O).run();
}
