// Exhaust all fillings of prescribed odd binary tetrahedral cycles on nine points.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <stdexcept>
#include <sstream>
#include <string>
using namespace std;
using B=unsigned __int128;
int size128(B x) {return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
int bit128(B x){return uint64_t(x)?countr_zero(uint64_t(x)):64+countr_zero(uint64_t(x>>64));}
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
};
struct Side {vector<Row> base, single;};
Side physical(const vector<int>& F,int off){
 array<Row,256> rows{};for(int j=0;j<(int)F.size();j++){int t=F[j],k=0;for(int bits=t;bits;bits&=bits-1,k++){auto& r=rows[t^(bits&-bits)];r.mask|=1u<<(off+j);if(k%2==0)r.pos|=1u<<(off+j);}}
 Side s;for(auto r:rows){int n=popcount(r.mask);if(n==1)s.single.push_back(r);else if(n>=2){if(n>3)throw logic_error("bad valence");s.base.push_back(r);}}return s;
}
int main(){string line;vector<vector<int>> us[5],vs[5];while(getline(cin,line)){if(line.empty())continue;istringstream in(line);int p;char tag;in>>tag>>p;int j=(p-2)/2,t;vector<int> f;while(in>>t)f.push_back(t);if(tag=='u')us[j].push_back(f);else if(tag=='v')vs[j].push_back(f);else return 2;}
 for(int j=0;j<5;j++){int p=2*j+2,b=15-p;Audit audit(15,26,{});unsigned long long pairs=0;
 for(auto const& fu:us[j])for(auto const& fv:vs[j]){pairs++;auto U=physical(fu,0),V=physical(fv,b);vector<Row> base=U.base;base.insert(base.end(),V.base.begin(),V.base.end());if(base.size()!=26)throw logic_error("eligible budget");vector<int> info=fu;info.push_back(-1);info.insert(info.end(),fv.begin(),fv.end());auto check=[&](int at,Row add){
 auto rows=base;if(at>=0){rows[at].mask|=add.mask;rows[at].pos|=add.pos;}auto prior=audit.multi+audit.failed;audit.window(rows,-1,-1,info);if(audit.multi+audit.failed>prior && prior<8){cout<<"investigate p "<<p<<" slot "<<at<<" bit "<<add.mask<<" f";for(int t:info)cout<<" "<<t;cout<<"\n";}};
 check(-1,{});for(int i=0;i<(int)U.base.size();i++)for(auto v:V.single)check(i,v);for(int i=0;i<(int)V.base.size();i++)for(auto u:U.single)check(i+U.base.size(),u);
 }
 cout<<"p "<<p<<" Us "<<us[j].size()<<" Vs "<<vs[j].size()<<" pairs "<<pairs<<" boards "<<audit.boards<<" dependent "<<audit.dependent<<" units "<<audit.units<<" unresolved "<<audit.multi+audit.failed<<endl;
 }}
