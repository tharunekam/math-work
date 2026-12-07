#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using Matching=std::array<int,7>;using Partners=std::array<int,14>;using Perm=std::array<int,14>;
Matching image(Matching e,const Perm& h){for(int &p:e){int x=h[p/14],y=h[p%14];p=14*std::min(x,y)+std::max(x,y);}std::sort(e.begin(),e.end());return e;}
Partners partners(const Matching& m){Partners p;for(int edge:m){int a=edge/14,b=edge%14;p[a]=b;p[b]=a;}return p;}
bool hamilton(Partners a,Partners b){int now=0;for(int k=1;k<=7;k++){now=b[a[now]];if(now==0)return k==7;}return false;}
struct Family{int id,mask;std::array<Partners,3> p;};
int main(){
 int n,k;std::cin>>n>>k;if(n!=17280||k!=96)throw std::runtime_error("bad universe");
 Perm g;for(int j=0;j<13;j++)g[j]=3*j%13;g[13]=13;
 Partners fixed;fixed[0]=13;fixed[13]=0;for(int j=1;j<13;j++)fixed[j]=13-j;
 std::vector<Matching> m(n);std::map<Matching,int> lookup;std::vector<Family> candidates;
 for(int i=0;i<n;i++){
  int mask;std::cin>>mask;for(int& x:m[i])std::cin>>x;
  Family f{i,mask,{}};Matching r=m[i];
  for(int h=0;h<3;h++){lookup[r]=i;f.p[h]=partners(r);r=image(r,g);}
  if(hamilton(fixed,f.p[0])&&hamilton(f.p[0],f.p[1]))candidates.push_back(f);
 }
 std::vector<Perm> perms(k);for(auto &p:perms){int d;std::cin>>d;for(int &x:p)std::cin>>x;}
 int M=candidates.size();std::vector<std::vector<int>> near(M);
 std::vector<std::vector<char>> ok(M,std::vector<char>(M,0));
 for(int i=0;i<M;i++)for(int j=i+1;j<M;j++){
  auto &a=candidates[i],&b=candidates[j];if(a.mask&b.mask)continue;
  if(std::all_of(b.p.begin(),b.p.end(),[&](const Partners& v){return hamilton(a.p[0],v);})){
   near[i].push_back(j);ok[i][j]=ok[j][i]=1;
  }
 }
 std::set<std::array<int,4>> known;unsigned count=0;
 for(int a=0;a<M;a++)for(int b:near[a])for(int c:near[b])if(ok[a][c])
  for(int d:near[c])if(ok[a][d]&&ok[b][d]){
   count++;
   std::array<int,4> base{candidates[a].id,candidates[b].id,candidates[c].id,candidates[d].id};
   auto canon=base;
   for(const auto& p:perms){auto rr=base;for(int &x:rr)x=lookup.at(image(m[x],p));std::sort(rr.begin(),rr.end());canon=std::min(canon,rr);}
   if(known.insert(canon).second){std::cout<<"model";for(int x:canon)std::cout<<" "<<x;std::cout<<"\n";}
  }
 std::cout<<"total "<<M<<" "<<count<<" "<<known.size()<<std::endl;
}
