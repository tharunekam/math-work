#include <sstream>
// Enumerate fourteen five-sets with fixed minimal odd boundary, choosing two exterior vertices.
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
using B=unsigned __int128;
struct Row {unsigned mask=0,pos=0;};
struct Audit{
 int b,lower;
 vector<int> odd;
 unsigned long long leaf=0,fill=0,dense=0,boards=0,dependent=0,multi=0,units=0,failed=0;
 array<int,512> tri_id{};
 vector<int> tets,fives,placement;
 vector<B> bd;
 vector<int> chosen;
 Audit(int top,int lo,vector<int> ob):b(top),lower(lo),odd(move(ob)){
  for(unsigned i=0;i<256;i++){
   if(popcount(i)==4){tri_id[i]=tets.size();tets.push_back(i);}
   if(popcount(i)==5)fives.push_back(i);
  }
  for(unsigned t:fives){B x=0;for(unsigned f=t;f;f&=f-1)x|=B(1)<<tri_id[t^(f&-f)];bd.push_back(x);}
 }
 void window(const vector<Row>&rows,int skip,int skip2,const vector<int>&facets){
  boards++;
  array<unsigned,16> pivots{};int rank=0;
  vector<Row> doubles,oddRows;
  for(int j=0;j<(int)rows.size();j++)if(j!=skip&&j!=skip2){
   Row r=rows[j];unsigned x=r.mask;
   while(x){int k=countr_zero(x);if(pivots[k])x^=pivots[k];else{pivots[k]=x;rank++;break;}}
   if(popcount(r.mask)==2)doubles.push_back(r);
   if(popcount(r.mask)%2)oddRows.push_back(r);
  }
  if(rank!=b){dependent++;return;}
  unsigned all=(1u<<b)-1;
  auto grow=[&](unsigned s,bool needsSign){
   unsigned vertices=1,prior=0;
   while(prior!=vertices){
    prior=vertices;
    for(Row e:doubles) if((vertices&e.mask) && (!needsSign || popcount((s^e.pos)&e.mask)==1))vertices|=e.mask;
   }
   return vertices==all;
  };
  // Build an ordinary signed forest and its signed component gauges.
  array<unsigned,16> component{},gauges{};
  unsigned waiting=all; int count=0;
  while(waiting){
   unsigned reached=waiting&-waiting, signs=0,prior=0;
   while(prior!=reached){
    prior=reached;
    for(Row e:doubles)if((e.mask&reached)&&(e.mask&~reached)){
     unsigned oldBit=e.mask&reached,newBit=e.mask&~reached;
     int required=1^(bool(oldBit&e.pos))^(bool(newBit&e.pos))^(bool(oldBit&signs));
     if(required)signs|=newBit;
     reached|=newBit;
    }
   }
   component[count]=reached;gauges[count++]=signs;waiting^=reached;
  }
  auto score=[](Row r,unsigned signs,unsigned comp){
   unsigned m=r.mask&comp;return popcount(m)-2*popcount((signs^r.pos)&m);
  };
  if(count>1){multi++;return;}
  for(Row r:oddRows)if(abs(score(r,gauges[0],all))==1){units++;return;}
  for(unsigned s=0;s<(1u<<(b-1));s++){
   bool singleton=false;
   for(Row r:oddRows)if(abs(popcount(r.mask)-2*popcount((s^r.pos)&r.mask))==1){singleton=true;break;}
   if(singleton&&grow(s,true)){units++;return;}
  }
  if(++failed<20){cout<<"unresolved";for(auto t:facets)cout<<" "<<t;cout<<" skip "<<skip<<" "<<skip2<<"\n";}
 }
 void inspect(const vector<int>& F){if(F.size()!=16)throw logic_error("top size");array<Row,1024> all{};fill++;for(int j=0;j<16;j++){int t=F[j],i=0;for(int p=t;p;p&=p-1,i++){auto& r=all[t^(p&-p)];r.mask|=1u<<j;if(i%2==0)r.pos|=1u<<j;}}vector<Row> rows;for(auto r:all)if(popcount(r.mask)>=2)rows.push_back(r);if(rows.size()<31)return;dense++;if(rows.size()==31)window(rows,-1,-1,F);else if(rows.size()==32){for(int j=0;j<32;j++)window(rows,j,-1,F);}else throw logic_error("odd bound");}
};Audit audit(16,31,{});void inspect(const vector<int>& f){audit.inspect(f);}

struct DoubleCone {
 int n,old,b=16;
 unsigned w,z;
 vector<unsigned> triangles,tetra,tops,R,G;
 vector<Bits> triBoundary,topBoundary;
 vector<int> tf,ff;
 Bits target=0;
 uint64_t base_candidates=0, base_survive=0, tested_splits=0, full=0;
 DoubleCone(int n_,int old_,vector<unsigned> odd):n(n_),old(old_),w(1u<<(n-1)),z(1u<<(n-2)),tf(z,-1),ff(z,-1) {
  if (n<9||n>10||n-2<old) throw invalid_argument("ground");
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
   if(F.size()!=16) throw logic_error("size");
   array<int,12> degree{};
   for(auto t:F)for(unsigned p=t;p;p&=p-1)degree[countr_zero(p)]++;
   for(int i=old;i<n;i++)if(degree[i]<8)return;
   full++;
   vector<int> s(F.begin(),F.end()); inspect(s);
 }
 void select(const vector<int>& from,int i,int needed,auto&& done,Bits db=0,Bits picks=0) {
  if(!needed){done(db,picks);return;}
  for(int j=i;j<=int(from.size())-needed;j++){int t=from[j];G.push_back(t);select(from,j+1,needed-1,done,db^triBoundary[t],picks|(Bits(1)<<t));G.pop_back();}
 }
 void split(Bits H) {
  base_candidates++;
  int h=weight(H),r=R.size(),delta=16-r-h;
  if(delta<4)return;
  base_survive++;
  vector<int> inside,outside;for(int t=0;t<int(tetra.size());t++)((H>>t&1)?inside:outside).push_back(t);
  for(int g=2;g<=8-r;g++)for(int outsideCount=0;outsideCount<=g;outsideCount++){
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
  if(weight(H)>16-int(R.size())-4+4*left)return;
  if(!left){split(H);return;}
  for(int t=start;t<=int(tops.size())-left;t++){R.push_back(tops[t]);choose(left-1,t+1,H^topBoundary[t]);R.pop_back();}
 }
 void run(){
  for(int r=0;r<=6;r++)choose(r,0,target);
  cout<<"done n "<<n<<" known "<<old<<" bases "<<base_candidates<<" small "<<base_survive<<" splits "<<tested_splits<<" fillings "<<full<<'\n';
 }
};
int main(int argc,char**argv){if(argc!=2)return 2;int n=atoi(argv[1]);if(n==8){string line;while(getline(cin,line)){istringstream in(line);vector<int> f;int t;while(in>>t)f.push_back(t);if(!f.empty())inspect(f);}}else{vector<unsigned> O;unsigned t;while(cin>>t)O.push_back(t);DoubleCone(n,7,O).run();}cout<<"n "<<n<<" fills "<<audit.fill<<" dense "<<audit.dense<<" boards "<<audit.boards<<" dep "<<audit.dependent<<" disc "<<audit.multi<<" units "<<audit.units<<" failed "<<audit.failed<<endl;return audit.failed?1:0;}