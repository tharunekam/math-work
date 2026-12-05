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
 void run(const vector<int>& O,int w,int z,bool estimateOnly,auto&& act){
  array<int,10> pos{};int s=0;for(int i=0;i<10;i++)if(i!=w&&i!=z)pos[i]=s++;
  pos[z]=8;pos[w]=9;
  array<int,256> ti{},fi{};oldTets.clear();oldTops.clear();triangles.clear();bdy.clear();triangleBoundary.clear();
  for(int m=0;m<256;m++){if(popcount(unsigned(m))==3){ti[m]=triangles.size();triangles.push_back(m);}if(popcount(unsigned(m))==4){fi[m]=oldTets.size();oldTets.push_back(m);}if(popcount(unsigned(m))==5)oldTops.push_back(m);}
  for(auto t:oldTets){uint64_t x=0;for(int p=t;p;p&=p-1)x|=uint64_t(1)<<ti[t^(p&-p)];triangleBoundary.push_back(x);}
  for(auto t:oldTops){Bits x=0;for(int p=t;p;p&=p-1)x|=Bits(1)<<fi[t^(p&-p)];bdy.push_back(x);}
  Bits target=0;uint64_t link=0;
  for(int t:O){unsigned m=0;for(unsigned p=t;p;p&=p-1)m|=1u<<pos[countr_zero(p)];if(m&512)continue;if(m&256)link|=uint64_t(1)<<ti[m^256];else target|=Bits(1)<<fi[m];}
  array<unsigned,1024> restore{};for(unsigned m=0;m<1024;m++)for(int i=0;i<10;i++)if(m&(1u<<pos[i]))restore[m]|=1u<<i;
  auto split=[&](Bits H){
   int r=R.size(),h=ones(H),delta=15-r-h;if(delta<0)return;
   vector<int> inside,outside;if(!estimateOnly)for(int i=0;i<int(oldTets.size());i++)((H>>i)&1?inside:outside).push_back(i);
   for(int g=0;g<=7-r;g++)if(9*g>=5*(r+g))for(int k=0;k<=g;k++){
    int desired=delta-2*k;
    if(desired<0||abs(int(popcount(link))-desired)>4*g||((desired^int(popcount(link)))&1)||g-k>h)continue;
    unsigned long long nc=choose_count(h,g-k)*choose_count(int(oldTets.size())-h,k);
    estimate+=nc;if(estimateOnly||!nc)continue;
    auto grab=[&](auto self,const vector<int>&list,int start,int remaining,Bits G,uint64_t edge,auto&& done)->void{
     if(!remaining){done(G,edge);return;}
     if(&list==&outside){if(abs(int(popcount(edge))-desired)>4*remaining)return;if(remaining==1){for(int i=start;i<(int)list.size();i++){int v=list[i];auto e=edge^triangleBoundary[v];if(popcount(e)==desired)done(G|(Bits(1)<<v),e);}return;}}
     for(int i=start;i<=int(list.size())-remaining;i++){int v=list[i];self(self,list,i+1,remaining-1,G|(Bits(1)<<v),edge^triangleBoundary[v],done);}
    };
    grab(grab,inside,0,g-k,0,link,[&](Bits G,uint64_t e){
     grab(grab,outside,0,k,G,e,[&](Bits all,uint64_t E){
      configs++;if(popcount(E)!=desired)return;matches++;
      vector<int> F=R;
      for(Bits x=all;x;x&=x-1)F.push_back(256|oldTets[first(x)]);
      for(Bits x=H^all;x;x&=x-1)F.push_back(512|oldTets[first(x)]);
      for(uint64_t x=E;x;x&=x-1)F.push_back(768|triangles[countr_zero(x)]);
      if(F.size()!=15)throw logic_error("size");
      unsigned used=0;for(auto& f:F){f=restore[f];used|=f;}if(used!=1023)return;
      tested++;sort(F.begin(),F.end());act(F);
     });
    });
   }
  };
  auto rows=[&](auto self,int lo,Bits H)->void{
   split(H);if(R.size()==3)return;
   for(int i=lo;i<int(oldTops.size());i++){R.push_back(oldTops[i]);self(self,i+1,H^bdy[i]);R.pop_back();}
  };rows(rows,0,target);
 }
};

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
  if(count>1){
   vector<vector<int>> values;
   for(int j=0;j<(int)rows.size();j++)if(j!=skip&&j!=skip2){
    vector<int> v(count);for(int k=0;k<count;k++)v[k]=score(rows[j],gauges[k],component[k]);
    if(any_of(v.begin(),v.end(),[](int x){return x!=0;}))values.push_back(v);
   }
   vector<vector<int>> square;
   auto unit=[&](){
    vector<vector<long long>> mat;for(auto &v:square)mat.emplace_back(v.begin(),v.end());
    long long d=1;
    for(int k=0;k<count-1;k++){
     int l=k;while(l<count && !mat[l][k])l++;if(l==count)return false;
     if(l!=k)swap(mat[l],mat[k]);
     for(int i=k+1;i<count;i++)for(int j=k+1;j<count;j++)mat[i][j]=(mat[i][j]*mat[k][k]-mat[i][k]*mat[k][j])/d;
     d=mat[k][k];
    }
    return llabs(mat.back().back())==1;
   };
   auto test=[&](auto self,int start)->bool{
    if(int(square.size())==count)return unit();
    for(int i=start;i<=int(values.size())-count+int(square.size());i++){square.push_back(values[i]);if(self(self,i+1))return true;square.pop_back();}
    return false;
   };
   if(count<=6 && test(test,0)){units++;return;}
   multi++;return;
  }
  for(Row r:oddRows)if(abs(score(r,gauges[0],all))==1){units++;return;}
  for(unsigned s=0;s<(1u<<(b-1));s++){
   bool singleton=false;
   for(Row r:oddRows)if(abs(popcount(r.mask)-2*popcount((s^r.pos)&r.mask))==1){singleton=true;break;}
   if(singleton&&grow(s,true)){units++;return;}
  }
  if(++failed<20){cout<<"unresolved";for(auto t:facets)cout<<" "<<t;cout<<" skip "<<skip<<" "<<skip2<<"\n";}
 }
void inspect(const vector<int>&F,const vector<int>&O){array<Row,1024> all{};for(int j=0;j<15;j++){unsigned f=F[j];int i=0;for(unsigned p=f;p;p&=p-1,i++){auto& r=all[f^(p&-p)];r.mask|=1u<<j;if(!(i%2))r.pos|=1u<<j;}}vector<Row> rows;vector<int> actual;for(int i=0;i<1024;i++){auto r=all[i];int n=popcount(r.mask);if(n%2)actual.push_back(i);if(n>=2)rows.push_back(r);}if(actual!=O)throw logic_error("wrong boundary");if(rows.size()<26)return;dense++;if(rows.size()==26){window(rows,-1,-1,F);return;}if(rows.size()!=27)throw logic_error("more than 27 active rows");for(int k=0;k<27;k++)window(rows,k,-1,F);}}; 
int main(int argc,char**argv){if(argc!=3)return 2;string line;int ix=-1;while(getline(cin,line)){ix++;if(ix<atoi(argv[1])||ix>=atoi(argv[2]))continue;istringstream in(line);int n;in>>n;vector<int>W(n),O;for(int& w:W)in>>w;int x;while(in>>x)O.push_back(x);sort(O.begin(),O.end());if(O.size()!=21)return 2;vector<array<int,10>> aut;array<int,10> deg{},perm{};for(auto t:O)for(int i=0;i<10;i++)deg[i]+=(t>>i)&1;array<int,1024> seen{};for(auto t:O)seen[t]=1;auto search=[&](auto self,int i,int used)->void{if(i==10){for(int t:O){int m=0;for(int p=t;p;p&=p-1)m|=1<<perm[countr_zero(unsigned(p))];if(!seen[m])return;}aut.push_back(perm);return;}for(int j=0;j<10;j++)if(!(used&(1<<j))&&deg[i]==deg[j]){perm[i]=j;self(self,i+1,used|(1<<j));}};if(ix>=38)search(search,0,0);auto canonical=[&](int w,int z){for(auto const& p:aut)if(pair<int,int>(p[w],p[z])<pair<int,int>(w,z))return false;return true;};TwoVertices gen;Audit au(15,26,O);set<array<short,15>>unique;for(auto w:W)for(int z=0;z<10;z++)if(z!=w&&canonical(w,z))gen.run(O,w,z,false,[&](const vector<int>&F){array<short,15>key;copy(F.begin(),F.end(),key.begin());if(unique.insert(key).second)au.inspect(F,O);});cout<<"type "<<ix<<" estimate "<<gen.estimate<<" matches "<<gen.matches<<" full "<<gen.tested<<" distinct "<<unique.size()<<" dense "<<au.dense<<" boards "<<au.boards<<" dep "<<au.dependent<<" disc "<<au.multi<<" units "<<au.units<<" unresolved "<<au.failed<<endl;if(au.failed)return 1;}}