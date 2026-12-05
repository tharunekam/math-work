// Exhaust all fillings of prescribed odd binary tetrahedral cycles on nine points.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using B=unsigned __int128;
int size128(B x) {return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
int bit128(B x){return uint64_t(x)?countr_zero(uint64_t(x)):64+countr_zero(uint64_t(x>>64));}
struct Row {unsigned mask=0,pos=0;};
struct Audit{
 int b,lower; bool relativeTrivalent=false;
 vector<int> odd;
 unsigned long long leaf=0,fill=0,dense=0,boards=0,dependent=0,multi=0,units=0,failed=0,trivalent=0;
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
  if(relativeTrivalent){
   for(Row r:oddRows)if(popcount(r.mask)!=3)abort();
   for(int i=0;i<(int)rows.size();i++)if(i!=skip&&i!=skip2&&popcount(rows[i].mask)>3)abort();
   if(oddRows.empty())abort();
   trivalent++;return;
  }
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
  fill++;
  array<Row,512> bymask{};
  for(int j=0;j<b;j++){
   unsigned t=facets[j];int k=0;
   for(unsigned f=t;f;f&=f-1,k++){auto& r=bymask[t^(f&-f)];r.mask|=1u<<j;if(k%2==0)r.pos|=1u<<j;}
  }
  vector<Row> rows;for(auto r:bymask)if(popcount(r.mask)>=2)rows.push_back(r);
  if((int)rows.size()<lower)return;
  if((int)rows.size()>lower+2){cerr<<"unhandled excess rows\n";exit(2);}
  dense++;window(rows,-1,-1,facets);
  if((int)rows.size()>lower)for(int k=0;k<(int)rows.size();k++)window(rows,k,-1,facets);
  if((int)rows.size()>lower+1)for(int j=0;j<(int)rows.size();j++)for(int k=0;k<j;k++)window(rows,k,j,facets);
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
  cout<<"columns "<<b<<" lower_rows "<<lower<<" leaves "<<leaf<<" fillings "<<fill<<" dense "<<dense<<" boards "<<boards<<" binary_rank_failure "<<dependent<<" unresolved_multicomponent "<<multi<<" relative_trivalent_connected "<<trivalent<<" signed_tree_units "<<units<<" unresolved "<<failed<<"\n";
 }
};
int main(int argc,char**argv){
 if(argc!=3&&argc!=4)return 2;
 int b=atoi(argv[1]),m=atoi(argv[2]);if(b<1||b>15)return 2;
 int count=0,mask;vector<int> O;cin>>count;
 while(cin>>mask)O.push_back(mask);
 if(O.empty())return 2;
 Audit a(b,m,O);a.relativeTrivalent=argc==4;
 if(a.relativeTrivalent&&O.size()!=20)return 2;
 a.run();return (a.failed||a.multi)?1:0;
}
