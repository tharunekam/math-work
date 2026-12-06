// Independent brute subset enumeration, no DFS pruning by overlaps.
#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint32_t;
using V=std::array<int,3>;
std::vector<U> lines(V d){std::set<U> out;for(int x=0;x<3;++x)for(int y=0;y<3;++y)for(int z=0;z<3;++z){U l=0;for(int a=0;a<3;++a)l|=1u<<(((x+a*d[0])%3)*9+((y+a*d[1])%3)*3+(z+a*d[2])%3);out.insert(l);}return {out.begin(),out.end()};}
int main(){std::vector<V> ds={{1,0,0},{0,1,0},{0,0,1},{1,1,1}};std::vector<U> all;for(int x=0;x<3;++x)for(int y=0;y<3;++y)for(int z=0;z<3;++z){if(x==1||(!x&&y==1)||(!x&&!y&&z==1)){auto ls=lines({x,y,z});all.insert(all.end(),ls.begin(),ls.end());}}assert(all.size()==117);for(int m=2;m<=4;++m){std::vector<std::pair<U,int>> ls;for(int j=0;j<m;++j)for(U l:lines(ds[j]))ls.push_back({l,j});U fixed1=0,fixed2=0;for(auto [l,j]:ls){if(l&1){if(j==0)fixed1=l;if(j==1)fixed2=l;}}assert(fixed1&&fixed2);std::vector<std::pair<U,int>> opt;for(auto [l,j]:ls)if(l!=fixed1&&l!=fixed2&&!(l&((fixed1|fixed2)^1)))opt.push_back({l,j});assert(opt.size()<=22);std::map<std::vector<int>,uint64_t> hist;uint64_t total=0;
for(U b=0;b<(1u<<opt.size());++b){++total;U covered=fixed1|fixed2,shorts=1;std::vector<int> counts(m);counts[0]=counts[1]=1;for(unsigned i=0;i<opt.size();++i)if((b>>i)&1){auto [l,j]=opt[i];shorts|=covered&l;covered|=l;++counts[j];}if(std::any_of(counts.begin(),counts.end(),[](int x){return x==0;}))continue;bool ok=true;for(auto [l,j]:ls)if(std::popcount(l&shorts)>1){ok=false;break;}if(!ok)continue;for(U l:all)if(std::popcount(l&shorts)>2){ok=false;break;}if(!ok)continue;
std::vector<int> degrees;for(int p=0;p<27;++p)if((shorts>>p)&1){int a=((fixed1>>p)&1)+((fixed2>>p)&1);for(unsigned i=0;i<opt.size();++i)if((b>>i)&1)a+=(opt[i].first>>p)&1;degrees.push_back(a);}std::sort(degrees.begin(),degrees.end());std::sort(counts.begin(),counts.end());int E=0;for(int d:degrees)E+=d-1;int r=std::popcount(b)+2,o=degrees.size();assert(3*r+2*E-o<=29);assert(m>3||3*r+2*E-o<=27);assert(m>2||E==o);std::vector<int> key{r,E,E+o,o};++hist[key];}
std::cout<<"directions "<<m<<" options "<<opt.size()<<" subsets "<<total<<'\n';for(auto [k,c]:hist){for(int x:k)std::cout<<x<<' ';std::cout<<": "<<c<<'\n';}}
}
