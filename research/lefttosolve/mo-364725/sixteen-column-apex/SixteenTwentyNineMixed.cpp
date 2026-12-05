// Exhaust all fillings of prescribed odd binary tetrahedral cycles on nine points.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <set>
#include <stdexcept>
using namespace std;
using B=unsigned __int128;
int size128(B x) {return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
int bit128(B x){return uint64_t(x)?countr_zero(uint64_t(x)):64+countr_zero(uint64_t(x>>64));}
struct Row {unsigned mask=0,pos=0;};
struct Audit{
 int b,lower;set<vector<int>> uniqueU; vector<vector<int>> vs;
 unsigned long long welded=0,badtype=0,eligiblepair=0,overlap=0;
 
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
   if(count<=8)for(unsigned signs=1;signs<(1u<<b);signs++){
    bool valid=true;
    for(int k=0;k<count&&valid;k++){
     unsigned root=component[k]&-component[k];if(signs&root){valid=false;break;}
     unsigned reached=root,earlier=0;
     while(earlier!=reached){earlier=reached;for(Row e:doubles)if((reached&e.mask)&&popcount((signs^e.pos)&e.mask)==1)reached|=e.mask;}
     valid=(reached==component[k]);
    }
    if(!valid)continue;
    values.clear();square.clear();
    for(int j=0;j<int(rows.size());j++)if(j!=skip&&j!=skip2){vector<int> v(count);for(int k=0;k<count;k++)v[k]=score(rows[j],signs,component[k]);if(any_of(v.begin(),v.end(),[](int a){return a!=0;}))values.push_back(v);}
    if(test(test,0)){units++;return;}
   }
   multi++;cout<<"multi";for(auto t:facets)cout<<" "<<t;cout<<" components "<<count<<"\n";return;
  }
  for(Row r:oddRows)if(abs(score(r,gauges[0],all))==1){units++;return;}
  for(unsigned s=0;s<(1u<<(b-1));s++){
   bool singleton=false;
   for(Row r:oddRows)if(abs(popcount(r.mask)-2*popcount((s^r.pos)&r.mask))==1){singleton=true;break;}
   if(singleton&&grow(s,true)){units++;return;}
  }
  if(++failed<20){cout<<"unresolved";for(auto t:facets)cout<<" "<<t;cout<<" skip "<<skip<<" "<<skip2<<"\n";}
 }
 void pairs(const vector<int>& U,const vector<int>& V){
  for(int t:V)if(binary_search(U.begin(),U.end(),t)){overlap++;return;}
  vector<int> fs=U;fs.insert(fs.end(),V.begin(),V.end());if(fs.size()!=16)throw logic_error("size");
  array<Row,512> row{};vector<int> active;
  for(int j=0;j<16;j++){int k=0;unsigned t=fs[j];for(unsigned p=t;p;p&=p-1,k++){
    int r=t^(p&-p);if(!row[r].mask)active.push_back(r);row[r].mask|=1u<<j;if(!(k&1))row[r].pos|=1u<<j;
  }}
  vector<Row> rows;unsigned at=(1u<<U.size())-1;
  for(int id:active){auto r=row[id];int a=popcount(r.mask&at),v=popcount(r.mask&~at);
   int diff=(a&~1)+(v&~1);if(diff>=2)rows.push_back(r);
  }
  if(rows.size()<29){badtype++;return;}if(rows.size()>30)throw logic_error("two-color budget");
  eligiblepair++;int previous=b;b=16;if(rows.size()==29)window(rows,-1,-1,fs);else for(int skip=0;skip<30;skip++)window(rows,skip,-1,fs);b=previous;
 }
 void inspect(int apex,B links){
  vector<int> U;for(int j:chosen)U.push_back(placement[fives[j]]);
  while(links){int k=bit128(links);links&=links-1;U.push_back((1<<apex)|placement[tets[k]]);}
  sort(U.begin(),U.end());if(!uniqueU.insert(U).second)return;fill++;
  if(b>=11){
    unsigned used=0,old=0;for(int x:U)used|=x;for(int x:odd)old|=x;
    for(unsigned p=used&~old;p;p&=p-1){unsigned v=p&-p;int d=0;for(int t:U)if(t&v)d++;if(d==5){welded++;return;}}
  }
  for(const auto& V:vs)pairs(U,V);
 }
 void vfamilies(){
  int p=16-b;
  if(p==1){for(unsigned t=0;t<512;t++)if(popcount(t)==5)vs.push_back({int(t)});}
  else if(p==5){for(unsigned s=0;s<512;s++)if(popcount(s)==6)for(unsigned a=s;a;a&=a-1){
   vector<int> v;for(unsigned z=s;z;z&=z-1)if((z&-z)!=(a&-a))v.push_back(s^(z&-z));vs.push_back(v);
  }}
  else if(p==11){for(unsigned s=0;s<512;s++)if(popcount(s)==7)for(unsigned shortSide=s;shortSide;shortSide=(shortSide-1)&s)if(popcount(shortSide)==3){
   vector<int> cut;for(unsigned x=shortSide;x;x&=x-1)for(unsigned y=s^shortSide;y;y&=y-1)cut.push_back(s^(x&-x)^(y&-y));
   for(int t:cut){vector<int> v=cut;v.erase(find(v.begin(),v.end(),t));vs.push_back(v);}
  }}
  else throw invalid_argument("U size");
 }
 void choose(int apex,int g,int lo,B x){
  int left=g-int(chosen.size()),desired=b-g;
  int w=size128(x);
  if(abs(w-desired)>5*left)return;
  if(!left){leaf++;if(w==desired)inspect(apex,x);return;}
  for(int i=lo;i<=(int)fives.size()-left;i++){chosen.push_back(i);choose(apex,g,i+1,x^bd[i]);chosen.pop_back();}
 }
 void run(){
  vfamilies();
  for(int apex=0;apex<9;apex++){
   placement.assign(256,0);array<int,512> inverse{};
   for(int x=0;x<256;x++){
    placement[x]=((x>>apex)<<(apex+1))+(x&((1<<apex)-1));inverse[placement[x]]=x;
   }
   B target=0;for(int t:odd)if(!(t>>apex&1))target^=B(1)<<tri_id[inverse[t]];
   for(int g=0;9*g<=4*b;g++)choose(apex,g,0,target);
  }
  cout<<"columns "<<b<<" lower_rows "<<lower<<" leaves "<<leaf<<" fillings "<<fill<<" dense "<<dense<<" boards "<<boards<<" binary_rank_failure "<<dependent<<" unresolved_multicomponent "<<multi<<" signed_tree_units "<<units<<" Vheads "<<vs.size()<<" welded "<<welded<<" overlap "<<overlap<<" rejected "<<badtype<<" accepted "<<eligiblepair<<" unresolved "<<failed<<"\n";
 }
};
int main(){vector<vector<int>> types={{39,43,53,58,60,71,75,85,90,92,102,105,108,113,114},{15,23,30,43,46,51,60,77,78,85,90,102,105,113,114,116,120}};for(auto O:types)for(int u:{15,11,5}){Audit a(u,29,O);cout<<"weight "<<O.size()<<" ";a.run();if(a.multi||a.failed)return 1;}}