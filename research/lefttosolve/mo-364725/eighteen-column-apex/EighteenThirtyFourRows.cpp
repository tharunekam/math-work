#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
using Mask = unsigned;
using Bits = unsigned __int128;
int ones(Bits x) { return popcount(uint64_t(x)) + popcount(uint64_t(x >> 64)); }
int first(Bits x) {return uint64_t(x) ? countr_zero(uint64_t(x)) : 64+countr_zero(uint64_t(x>>64));}
unsigned long long choose_count(int n,int k){if(k>n||k<0)return 0;unsigned long long x=1;for(int i=1;i<=k;i++)x=x*(n+1-i)/i;return x;}
struct TwoVertices{
 vector<int> R,oldTets,oldTops,triangles;vector<Bits> bdy;vector<uint64_t> triangleBoundary;
 unsigned long long estimate=0,configs=0,matches=0,tested=0;
 void run(int oldN,const vector<int>& O,int w,int z,bool estimateOnly,auto&& act){
  int n=oldN;
  array<int,10> pos{};int s=0;for(int i=0;i<n;i++)if(i!=w&&i!=z)pos[i]=s++;
  pos[z]=8;pos[w]=9;
  array<int,256> ti{},fi{};oldTets.clear();oldTops.clear();triangles.clear();bdy.clear();triangleBoundary.clear();
  for(int m=0;m<(1<<(n-2));m++){if(popcount(unsigned(m))==3){ti[m]=triangles.size();triangles.push_back(m);}if(popcount(unsigned(m))==4){fi[m]=oldTets.size();oldTets.push_back(m);}if(popcount(unsigned(m))==5)oldTops.push_back(m);}
  for(auto t:oldTets){uint64_t x=0;for(int p=t;p;p&=p-1)x|=uint64_t(1)<<ti[t^(p&-p)];triangleBoundary.push_back(x);}
  for(auto t:oldTops){Bits x=0;for(int p=t;p;p&=p-1)x|=Bits(1)<<fi[t^(p&-p)];bdy.push_back(x);}
  Bits target=0;uint64_t link=0;
  for(int t:O){unsigned m=0;for(unsigned p=t;p;p&=p-1)m|=1u<<pos[countr_zero(p)];if(m&512)continue;if(m&256)link|=uint64_t(1)<<ti[m^256];else target|=Bits(1)<<fi[m];}
  array<unsigned,1024> restore{};for(unsigned m=0;m<1024;m++)for(int i=0;i<n;i++)if(m&(1u<<pos[i]))restore[m]|=1u<<i;
  auto split=[&](Bits H){
   int r=R.size(),h=ones(H),delta=18-r-h;if(delta<0)return;
   vector<int> inside,outside;if(!estimateOnly)for(int i=0;i<int(oldTets.size());i++)((H>>i)&1?inside:outside).push_back(i);
   for(int g=0;g<=10-r;g++)if((n-1)*g>=5*(r+g))for(int k=0;k<=g;k++){
    int desired=delta-2*k;
    if(desired<0||abs(int(popcount(link))-desired)>4*g||((desired^int(popcount(link)))&1)||g-k>h)continue;
    unsigned long long nc=choose_count(h,g-k)*choose_count(int(oldTets.size())-h,k);
    estimate+=nc;if(estimateOnly||!nc)continue;
    auto grab=[&](auto self,const vector<int>&list,int start,int remaining,Bits G,uint64_t edge,auto&& done)->void{
     if(!remaining){done(G,edge);return;}
     for(int i=start;i<=int(list.size())-remaining;i++){int v=list[i];self(self,list,i+1,remaining-1,G|(Bits(1)<<v),edge^triangleBoundary[v],done);}
    };
    grab(grab,inside,0,g-k,0,link,[&](Bits G,uint64_t e){
     grab(grab,outside,0,k,G,e,[&](Bits all,uint64_t E){
      configs++;if(popcount(E)!=desired)return;matches++;
      vector<int> F=R;
      for(Bits x=all;x;x&=x-1)F.push_back(256|oldTets[first(x)]);
      for(Bits x=H^all;x;x&=x-1)F.push_back(512|oldTets[first(x)]);
      for(uint64_t x=E;x;x&=x-1)F.push_back(768|triangles[countr_zero(x)]);
      if(F.size()!=18)throw logic_error("size");
      unsigned used=0;for(auto& f:F){f=restore[f];used|=f;}if(used!=(1u<<n)-1)return;
      tested++;sort(F.begin(),F.end());act(F);
     });
    });
   }
  };
  auto rows=[&](auto self,int lo,Bits H)->void{
   split(H);if(R.size()==4)return;
   for(int i=lo;i<int(oldTops.size());i++){R.push_back(oldTops[i]);self(self,i+1,H^bdy[i]);R.pop_back();}
  };rows(rows,0,target);
 }
};

using B=unsigned __int128;
struct Row {unsigned mask=0,pos=0;};
struct Audit{
 int b,lower;
 vector<int> odd;
 unsigned long long field3=0,leaf=0,fill=0,dense=0,boards=0,dependent=0,multi=0,units=0,failed=0;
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
  array<unsigned,20> pivots{};int rank=0;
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
  array<unsigned,20> component{},gauges{};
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
  array<array<int,18>,18> tern{};int rr=0;for(int i=0;i<(int)rows.size();i++)if(i!=skip&&i!=skip2){array<int,18> v{};for(int j=0;j<b;j++)if(rows[i].mask>>j&1)v[j]=(rows[i].pos>>j&1)?1:2;for(int j=0;j<b;j++)if(v[j]){if(!tern[j][j]){int n=v[j];for(int k=j;k<b;k++)tern[j][k]=v[k]*n%3;rr++;break;}int h=v[j];for(int k=j;k<b;k++)v[k]=(v[k]+(3-h)*tern[j][k])%3;}}if(rr<b){field3++;return;}
  if(++failed<20){cout<<"unresolved";for(auto t:facets)cout<<" "<<t;cout<<" skip "<<skip<<" "<<skip2<<"\n";}
 }
 void inspect(const vector<int>& F){if(F.size()!=18)throw logic_error("top size");array<Row,2048> all{};fill++;for(int j=0;j<18;j++){int t=F[j],i=0;for(int p=t;p;p&=p-1,i++){auto& r=all[t^(p&-p)];r.mask|=1u<<j;if(i%2==0)r.pos|=1u<<j;}}vector<Row> rows;for(auto r:all)if(popcount(r.mask)>=2)rows.push_back(r);if(rows.size()<34)return;dense++;if(rows.size()>37)throw logic_error("odd bound");int dels=rows.size()-34;unsigned quick[18]={};int qr=0;for(auto row:rows){unsigned x=row.mask;while(x){int k=countr_zero(x);if(quick[k])x^=quick[k];else{quick[k]=x;++qr;break;}}}if(qr<18){unsigned long long skipped=choose_count(rows.size(),34);boards+=skipped;dependent+=skipped;return;}if(!dels)window(rows,-1,-1,F);else if(dels==1)for(int i=0;i<(int)rows.size();i++)window(rows,i,-1,F);else if(dels==2){for(int j=1;j<(int)rows.size();j++)for(int i=0;i<j;i++)window(rows,i,j,F);}else{for(int k=2;k<(int)rows.size();k++){auto other=rows;other.erase(other.begin()+k);for(int j=1;j<k;j++)for(int i=0;i<j;i++)window(other,i,j,F);}}}
};Audit audit(18,34,{});void inspect(const vector<int>& f){audit.inspect(f);}


struct DoubleCone {
 int n,old,b=18;
 unsigned w,z;
 vector<unsigned> triangles,tetra,tops,R,G;
 vector<Bits> triBoundary,topBoundary;
 vector<int> tf,ff;
 Bits target=0;
 uint64_t base_candidates=0, base_survive=0, tested_splits=0, full=0;
 DoubleCone(int n_,int old_,vector<unsigned> odd):n(n_),old(old_),w(1u<<(n-1)),z(1u<<(n-2)),tf(z,-1),ff(z,-1) {
  if (n<9||n>11||n-2<old) throw invalid_argument("ground");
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
   for(Bits x=bd;x;x&=x-1)F.push_back(z|w|triangles[first(x)]);
   for(Bits x=(H^Gb);x;x&=x-1)F.push_back(w|tetra[first(x)]);
   if(F.size()!=18) throw logic_error("size");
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
  int h=ones(H),r=R.size(),delta=18-r-h;
  if(delta<0)return;
  base_survive++;
  vector<int> inside,outside;for(int t=0;t<int(tetra.size());t++)((H>>t&1)?inside:outside).push_back(t);
  for(int g=2;g<=10-r;g++)for(int outsideCount=0;outsideCount<=g;outsideCount++){
    int desired=delta-2*outsideCount;
    if((desired>0&&desired<4) || g+desired<8 || 4*g<desired || g-outsideCount>h)continue;
    select(inside,0,g-outsideCount,[&](Bits d1,Bits p1){
     select(outside,0,outsideCount,[&](Bits d2,Bits p2){
       tested_splits++;auto bd=d1^d2;if(ones(bd)==desired)check(H,bd,p1|p2);
     });
    });
  }
 }
 void choose(int left,int start,Bits H) {
  int finalR=R.size()+left;int sharedMin=finalR>=7?6:(finalR>=3?4:0);if(ones(H)>18-int(R.size())+4*left-sharedMin)return;
  if(!left){split(H);return;}
  for(int t=start;t<=int(tops.size())-left;t++){R.push_back(tops[t]);choose(left-1,t+1,H^topBoundary[t]);R.pop_back();}
 }
 void run(){
  for(int r=0;r<=7;r++)choose(r,0,target);
  cout<<"double n "<<n<<" known "<<old<<" bases "<<base_candidates<<" small "<<base_survive<<" splits "<<tested_splits<<" fillings "<<full<<'\n';
 }
};
int main(){string line;while(getline(cin,line)){istringstream in(line);int id,wgt,os,lo,hi;in>>id>>wgt>>os>>lo>>hi;int v;vector<int> O;while(in>>v)O.push_back(v);if(int(O.size())!=wgt)throw logic_error("input");for(int n=lo;n<=hi;n++){audit.field3=audit.fill=audit.dense=audit.boards=audit.dependent=audit.multi=audit.units=audit.failed=0;if(n>=os+2){vector<unsigned> ov(O.begin(),O.end());DoubleCone(n,os,ov).run();}else{TwoVertices gen;set<vector<int>> seen;for(int w=0;w<n;w++){if(n>os&&w!=n-1)continue;for(int z=0;z<n;z++)if(z!=w)gen.run(n,O,w,z,false,[&](vector<int>const&F){if(!seen.insert(F).second)return;inspect(F);});}}cout<<"id "<<id<<" type "<<wgt<<" "<<O[5]<<" n "<<n<<" fills "<<audit.fill<<" dense "<<audit.dense<<" boards "<<audit.boards<<" dep "<<audit.dependent<<" disc "<<audit.multi<<" units "<<audit.units<<" mod3fail "<<audit.field3<<" failed "<<audit.failed<<endl;if(audit.failed)return 1;}}}