#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using Row=std::array<int,4>;
using Mask=std::uint64_t;
using P=std::pair<Row,Row>;

Row product(Row a,Row b){
 return {a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]};
}
Row signedKey(Row a){Row b=a;for(int &x:b)x=-x;return std::min(a,b);}
int det3(int a,int b,int c,int d,int e,int f,int g,int h,int i){return a*(e*i-h*f)-b*(d*i-f*g)+c*(d*h-e*g);}
Row normal(Row a,Row b,Row c) {
 Row h{};
 for(int j=0;j<4;j++){
  std::array<int,3> k{};int z=0;
  for(int i=0;i<4;i++)if(i!=j)k[z++]=i;
  h[j]=(j%2?-1:1)*det3(a[k[0]],a[k[1]],a[k[2]],b[k[0]],b[k[1]],b[k[2]],c[k[0]],c[k[1]],c[k[2]]);
 }
 int g=0;for(int i:h)g=std::gcd(g,i);
 if(g){for(int &i:h)i/=g;}
 return signedKey(h);
}
int dot(Row a,Row b){return std::inner_product(a.begin(),a.end(),b.begin(),0);}
std::vector<int> primes(int a){
 std::vector<int> ps; a=std::abs(a);
 for(int p=2;p*p<=a;p++)if(a%p==0){ps.push_back(p);while(a%p==0)a/=p;}
 if(a>1)ps.push_back(a);return ps;
}
int main(int argc,char**argv) {
 const int r=argc>1?std::stoi(argv[1]):3;
 const Row I{1,0,0,1},s{0,-1,1,0},t{1,1,0,1},T{1,-1,0,1};
 std::map<Row,std::string> words{{signedKey(I),""}};
 for(int k=0;k<r;k++){
  auto copy=words;
  for(auto &[a,v]:copy)if(int(v.size())==k)for(auto [m,c]:std::vector<std::pair<Row,char>>{{s,'s'},{t,'t'},{T,'T'}})
   words.emplace(signedKey(product(a,m)),v+c);
 }
 assert(words.size()<=64);
 std::vector<P> rs;std::vector<Row> rows;
 std::cout<<"words";
 for(auto &[a,v]:words){
  std::cout<<" "<<(v.empty()?"1":v);
  Row b{a[0],a[2],a[1],a[3]},c{a[0],a[2],-a[1],-a[3]};
  rs.push_back({b,c});rows.push_back(b);rows.push_back(c);
 }
 std::cout<<"\n";
 std::set<Row> normals;for(size_t i=0;i<rows.size();i++)for(size_t j=0;j<i;j++)for(size_t k=0;k<j;k++){
  auto h=normal(rows[i],rows[j],rows[k]);if(h!=Row{})normals.insert(h);
 }
 std::map<int,std::set<Mask>> domains;
 for(auto h:normals){
  Mask generic=0;std::map<int,Mask> extra;
  for(size_t j=0;j<rs.size();j++){
   int a=dot(h,rs[j].first),b=dot(h,rs[j].second);Mask bit=Mask{1}<<j;
   if(!a||!b){generic|=bit;continue;}
   for(int p:primes(a))if(p>=5)extra[p]|=bit;
   for(int p:primes(b))if(p>=5)extra[p]|=bit;
  }
  domains[0].insert(generic);
  for(auto [p,mask]:extra)domains[p].insert(mask|generic);
 }
 for(int n:{3,4,5,6,7,8,9,11,12,13,15,17,19,25})for(int a=0;a<n;a++)for(int b=0;b<n;b++)for(int c=0;c<n;c++)for(int d=0;d<n;d++){
  if((a*d-b*c-1)%n)continue;
  Row x{a,b,c,d};Mask m=0;
  for(size_t j=0;j<rs.size();j++)if(dot(x,rs[j].first)%n==0||dot(x,rs[j].second)%n==0)m|=Mask{1}<<j;
  domains[-n].insert(m);
 }
 for(auto &[p,ms]:domains)for(Mask x:ms)std::cout<<p<<" "<<x<<"\n";
}
