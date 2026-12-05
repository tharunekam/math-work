#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;

using Vertex = uint16_t;
using Top = array<Vertex,6>;
using Ridge = array<Vertex,5>;
using Sparse = vector<pair<int,int>>;

vector<int> moore_faces(int d) {
  set<int> f;
  auto triangle=[&](int a,int b,int c) {
    for(int s=1;s<8;s++) f.insert(((s&1)?1<<a:0)|((s&2)?1<<b:0)|((s&4)?1<<c:0));
  };
  for(int i=0;i<3*d;i++){
    int j=(i+1)%(3*d),a=i%3,b=j%3;
    triangle(a,b,j+3);triangle(a,i+3,j+3);triangle(3*d+3,i+3,j+3);
  }
  return {f.begin(),f.end()};
}
vector<int> projective_faces() {
  set<int> f;
  for(string t:{"012","013","024","035","045","125","134","145","234","235"})
    for(int s=1;s<8;s++){int v=0;for(int k=0;k<3;k++)if(s>>k&1)v|=1<<(t[k]-'0');f.insert(v);}
  return {f.begin(),f.end()};
}
int image(int face,int d) {
  int result=0;
  for(int v=0;v<=21;v++)if(face>>v&1)
    result|=1<<(v<3?v:v==21?3*d+3:3+(v-3)%(3*d));
  return result;
}
struct Object {int side,moore,plane;};
struct Poset {
 vector<Object> objects;vector<vector<Vertex>> above;
 array<int64_t,6> f{};vector<Top> top;Top flag{};
 Poset(){
   auto p=projective_faces();
   for(int side=0;side<=2;side++)
     for(int m:moore_faces(side==0?6:side==1?2:3))
       for(int r:(side==2?vector<int>{0}:p))objects.push_back({side,m,r});
   if(objects.size()!=6465) abort();
   above.resize(objects.size());
   for(unsigned i=0;i<objects.size();i++){
     auto [s,m,r]=objects[i];int k2=image(m,2),k3=image(m,3);
     for(unsigned j=0;j<objects.size();j++)if(i!=j){
       auto [t,n,h]=objects[j];
       bool le=s==t&&!(m&~n)&&!(r&~h);
       if(s==0&&t==1)le=!(k2&~n)&&!(r&~h);
       if(s==0&&t==2)le=!(k3&~n);
       if(le)above[i].push_back(j);
     }
   }
   for(unsigned i=0;i<objects.size();i++)visit(i,0);
 }
 void visit(Vertex v,unsigned depth) {
   if(depth>=6)abort();
   flag[depth]=v;f[depth]++;
   if(depth==5)top.push_back(flag);
   for(Vertex w:above[v])visit(w,depth+1);
 }
};
struct Entry {Ridge row;int32_t column;};
Ridge omit(const Top& t,int d){Ridge r{};for(int i=0,k=0;i<6;i++)if(i!=d)r[k++]=t[i];return r;}
#ifndef W112_MODEL_ONLY
struct SignedDSU {
 vector<int> parent,size,sgn;vector<bool> twisted;
 explicit SignedDSU(int n):parent(n),size(n,1),sgn(n,1),twisted(n){iota(parent.begin(),parent.end(),0);}
 int find(int x){if(parent[x]==x)return x;int p=parent[x];parent[x]=find(p);sgn[x]*=sgn[p];return parent[x];}
 bool join(int u,int v,int ratio){
   int a=find(u),b=find(v),s=sgn[u]*sgn[v]*ratio;
   if(a==b){if(s<0)twisted[a]=true;return false;}
   if(size[a]<size[b])swap(a,b);
   parent[b]=a;sgn[b]=s;size[a]+=size[b];twisted[a]=twisted[a]||twisted[b];return true;
 }
};
template<class T>void array_json(const T& a){
 cout<<"[";bool f=true;for(auto x:a){if(!f)cout<<",";cout<<x;f=false;}cout<<"]";
}
int main(int argc,char**argv){
 const int apex=argc>1?stoi(argv[1]):-1;
 if(apex>=6465||apex< -1)return 2;
 Poset p;
 vector<Top> top;set<Ridge> reserved;
 for(const auto& t:p.top){
   auto pos=find(t.begin(),t.end(),apex);
   if(pos==t.end())top.push_back(t);else reserved.insert(omit(t,pos-t.begin()));
 }
 vector<Entry> all;all.reserve(top.size()*6);
 for(unsigned j=0;j<top.size();j++)for(int i=0;i<6;i++){
   auto r=omit(top[j],i);
   if(apex>=0&&(find(r.begin(),r.end(),apex)!=r.end()||reserved.count(r)))continue;
   all.push_back({r,int(j+1)*(i%2?-1:1)});
 }
 sort(all.begin(),all.end(),[](const Entry& x,const Entry& y){return x.row<y.row;});
 auto runs=[&](auto fn){for(size_t i=0;i<all.size();){size_t j=i+1;while(j<all.size()&&all[i].row==all[j].row)j++;fn(i,j);i=j;}};
 SignedDSU d(top.size());int64_t nrows=0,forest=0;map<int,int64_t> degrees;
 vector<int> order;
 runs([&](size_t i,size_t j){
   nrows++;degrees[j-i]++;
   if(j==i+2)order.push_back(i);
 });
 const unsigned seed=argc>2?stoul(argv[2]):0;
 if(seed){mt19937 rng(seed);for(size_t i=order.size();i>1;i--){const size_t j=uint64_t(rng())*i>>32;swap(order[i-1],order[j]);}}
 vector<int> forestRows;
 for(int i:order){int a=all[i].column,b=all[i+1].column;if(d.join(abs(a)-1,abs(b)-1,(a<0)==(b<0)?-1:1)){forest++;forestRows.push_back(i);}}
 map<int,int> id;vector<int> sizes;int twisted=0;
 for(unsigned j=0;j<top.size();j++){int q=d.find(j);if(!id.count(q)){id[q]=id.size();sizes.push_back(d.size[q]);twisted+=d.twisted[q];}}
 map<Sparse,Ridge> compressed;
 runs([&](size_t i,size_t j){
   map<int,int> v;
   for(size_t h=i;h<j;h++){int n=all[h].column,c=abs(n)-1;v[id[d.find(c)]]+=(n>0?1:-1)*d.sgn[c];}
   Sparse z;int first=0;
   for(auto [k,x]:v)if(x){if(!first)first=x>0?1:-1;z.push_back({k,first*x});}
   if(!z.empty())compressed.try_emplace(z,all[i].row);
 });
 vector<Ridge> extras;
 vector<bool> fixed(sizes.size());unsigned units=0;bool changed;
 do {
   changed=false;
   for(const auto& [row,physical]:compressed){
     int count=0,key=-1,value=0;
     for(auto [c,x]:row)if(!fixed[c]){count++;key=c;value=x;}
     if(count==1&&abs(value)==1){fixed[key]=true;units++;changed=true;extras.push_back(physical);}
   }
 }while(changed);
 map<Sparse,Ridge> remaining;
 for(const auto& [z,face]:compressed){
   Sparse u;int s=0;
   for(auto [c,x]:z)if(!fixed[c]){if(!s)s=x>0?1:-1;u.push_back({c,x*s});}
   if(!u.empty())remaining.try_emplace(u,face);
 }
 cout<<"{\"seed\":"<<seed<<",\"apex\":"<<apex<<",\"f\":";array_json(p.f);
 cout<<",\"total_top\":"<<p.top.size()<<",\"apex_unit\":"<<reserved.size()<<",\"remaining_top\":"<<top.size()<<",\"incidences\":"<<all.size()<<",\"nonzero_rows\":"<<nrows;
 cout<<",\"degrees\":{";bool first=true;for(auto [k,n]:degrees){if(!first)cout<<",";cout<<'"'<<k<<"\":"<<n;first=false;}cout<<"}";
 cout<<",\"forest\":"<<forest<<",\"sheets\":"<<sizes.size()<<",\"twisted_sheets\":"<<twisted<<",\"distinct_compressed_rows\":"<<compressed.size()<<",\"unit_sheet_pivots\":"<<units<<",\"residual_rank_required\":"<<sizes.size()-units<<",\"residual_row_types\":"<<remaining.size();
 cout<<",\"remaining_components\":[";first=true;for(unsigned c=0;c<sizes.size();c++)if(!fixed[c]){if(!first)cout<<",";cout<<"["<<c<<","<<sizes[c]<<"]";first=false;}cout<<"]";
 cout<<",\"remaining_rows\":[";first=true;for(const auto& [row,face]:remaining){if(!first)cout<<",";cout<<"[";bool f=true;for(auto [c,x]:row){if(!f)cout<<",";cout<<"["<<c<<","<<x<<"]";f=false;}cout<<"]";first=false;}cout<<"]}\n";
 if(forest+sizes.size()!=top.size())abort();
 if(argc>3) {
   if(units!=sizes.size()||apex<0)return 3;
   ofstream out(argv[3],ios::binary);if(!out)return 4;
   auto little=[&](unsigned x,unsigned n){for(unsigned k=0;k<n;k++)out.put((x>>(8*k))&255);};
   out.write("W112UNIT",8);little(apex,4);little(reserved.size(),4);little(forestRows.size(),4);little(extras.size(),4);
   auto append=[&](const Ridge& r){for(auto v:r)little(v,2);};
   for(const auto& r:reserved)append(r);
   for(auto i:forestRows)append(all[i].row);
   for(const auto& r:extras)append(r);
   if(!out)return 5;
 }
 return 0;
}

#endif
