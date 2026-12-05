// Exhaust all fillings of prescribed odd binary tetrahedral cycles on nine points.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <set>
using namespace std;
using B=unsigned __int128;
int size128(B x) {return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
int bit128(B x){return uint64_t(x)?countr_zero(uint64_t(x)):64+countr_zero(uint64_t(x>>64));}
struct Row {unsigned mask=0,pos=0;};
struct Audit{
 int b,lower;
 set<vector<int>> seen; unsigned long long welded=0, disconnected=0;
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
  if(count>1){disconnected++;return;}
  for(Row r:oddRows)if(abs(score(r,gauges[0],all))==1){units++;return;}
  for(unsigned s=0;s<(1u<<(b-1));s++){
   bool singleton=false;
   for(Row r:oddRows)if(abs(popcount(r.mask)-2*popcount((s^r.pos)&r.mask))==1){singleton=true;break;}
   if(singleton&&grow(s,true)){units++;return;}
  }
  if(++failed<20){cout<<"unresolved";for(auto t:facets)cout<<" "<<t;cout<<" skip "<<skip<<" "<<skip2<<"\n";}
 }
 void inspect(int apex,B links){
  vector<int> facets;
  for(int i:chosen)facets.push_back(placement[fives[i]]);
  while(links){int k=bit128(links);links&=links-1;facets.push_back((1<<apex)|placement[tets[k]]);}
  sort(facets.begin(),facets.end());
  if (!seen.insert(facets).second) return;
  fill++;
  unsigned old=0,used=0;for(auto t:odd)old|=t;for(auto t:facets)used|=t;
  for(unsigned p=used & ~old;p;p&=p-1){unsigned a=p&-p;int d=0;for(int t:facets) if(unsigned(t)&a) d++;if(d==5){welded++;return;}}

  array<Row,512> bymask{};
  for(int j=0;j<b;j++){
   unsigned t=facets[j];int k=0;
   for(unsigned f=t;f;f&=f-1,k++){auto& r=bymask[t^(f&-f)];r.mask|=1u<<j;if(k%2==0)r.pos|=1u<<j;}
  }
  vector<Row> rows;for(auto r:bymask)if(popcount(r.mask)>=2)rows.push_back(r);
  if((int)rows.size()<lower)return;
  if(int(rows.size())>lower+3) throw 1;
  dense++;
  vector<Row> chosenRows;
  auto sub=[&](auto self,int start)->void{
    if(int(chosenRows.size())==lower){window(chosenRows,-1,-1,facets);return;}
    for(int j=start;j<=int(rows.size())-(lower-int(chosenRows.size()));j++){chosenRows.push_back(rows[j]);self(self,j+1);chosenRows.pop_back();}
  };
  sub(sub,0);
 }
 void choose(int apex,int g,int lo,B x){
  int left=g-int(chosen.size()),desired=b-g;
  int w=size128(x);
  if(abs(w-desired)>5*left)return;
  if(!left){leaf++;if(w==desired)inspect(apex,x);return;}
  for(int i=lo;i<=(int)fives.size()-left;i++){chosen.push_back(i);choose(apex,g,i+1,x^bd[i]);chosen.pop_back();}
 }
 void run(){
  for(int apex=0;apex<9;apex++){
   placement.assign(256,0);array<int,512> inverse{};
   for(int x=0;x<256;x++){
    placement[x]=((x>>apex)<<(apex+1))+(x&((1<<apex)-1));inverse[placement[x]]=x;
   }
   B target=0;for(int t:odd)if(!(t>>apex&1))target^=B(1)<<tri_id[inverse[t]];
   for(int g=0;9*g<=4*b;g++)choose(apex,g,0,target);
  }
  cout<<"columns "<<b<<" lower_rows "<<lower<<" leaves "<<leaf<<" fillings "<<fill<<" dense "<<dense<<" boards "<<boards<<" binary_rank_failure "<<dependent<<" unresolved_multicomponent "<<multi<<" signed_tree_units "<<units<<" welded "<<welded<<" disconnected "<<disconnected<<" unresolved "<<failed<<"\n";
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 2;
 int b=atoi(argv[1]),m=atoi(argv[2]);if(b<1||b>15)return 2;
 int count=0,mask;vector<int> O;cin>>count;
 while(cin>>mask)O.push_back(mask);
 if(O.empty())return 2;
 Audit a(b,m,O);a.run();return (a.failed||a.multi)?1:0;
}

