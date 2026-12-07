#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <iostream>
#include <vector>
using P=unsigned;using States=std::bitset<160>;
int add(int a,int b){int x=0;for(int k:{1,3,9})x+=k*((a/k+b/k)%3);return x;}
int neg(int x){return add(x,x);}int rep(int x){return std::min(x,neg(x));}
bool apart(P x,P y){return std::popcount(x&y)<=1;}
struct Arrangement{P pts;States validA;};
struct Count{
 int orbit;P T,common;std::array<P,3> e3;std::array<P,5> b5;std::vector<P> allA,allB,edges;std::vector<std::array<P,7>> boardsA;std::array<P,7> now;
 std::vector<Arrangement> triples,pairs;unsigned long long boards=0;long sets=0,splits=0;
 void makeA(P remain,int d){if(!remain){assert(d==7);boardsA.push_back(now);return;}
  P pivot=remain&-remain;for(P a:allA)if((a&pivot)&&(a&remain)==a){now[d]=a;makeA(remain^a,d+1);}}
 States valid(P x){States b;for(size_t i=0;i<boardsA.size();i++)if(std::all_of(boardsA[i].begin(),boardsA[i].end(),[x](P a){return apart(x,a);}))b.set(i);return b;}
 std::array<std::vector<const Arrangement*>,27> through;
 void makeB(P remain,States s){if(!remain){boards+=s.count();splits++;for(size_t a=0;a<boardsA.size();a++)if(s[a]){std::cout<<orbit<<' '<<T<<' '<<common;for(auto x:boardsA[a])std::cout<<' '<<x;for(auto x:e3)std::cout<<' '<<x;for(auto x:b5)std::cout<<' '<<x;std::cout<<'\n';}return;}
  int pivot=std::countr_zero(remain);
  for(auto q:through[pivot])if((q->pts&remain)==q->pts){auto b=s&q->validA;if(b.any()){b5[(15-std::popcount(remain))/3]=q->pts;makeB(remain^q->pts,b);}}}
 void compute(P holes){
  T=((1u<<27)-1)^holes;int mid=0;for(int p=0;p<27;p++)if(holes>>p&1)mid=add(mid,p);
  common=(1u<<add(mid,1))|(1u<<add(mid,2));if((common&T)!=common)return;
  P S=T^common;for(int x=0;x<27;x++)if(S>>x&1)for(int y=x+1;y<27;y++)if(S>>y&1){
   P p=(1u<<x)|(1u<<y);if(rep(add(y,neg(x)))==1)edges.push_back(p);
   for(int z=y+1;z<27;z++)if(S>>z&1){auto b=p|(1u<<z);int sum=add(add(x,y),z);if(!sum)allA.push_back(b);else if(rep(sum)==1)allB.push_back(b);}}
  makeA(S,0);assert(boardsA.size()<=160);if(boardsA.empty())return;
  for(P b:allB)triples.push_back({b,valid(b)});for(auto &a:triples)for(int x=0;x<27;x++)if(a.pts>>x&1)through[x].push_back(&a);
  for(P b:edges)pairs.push_back({b,valid(b)});
  for(size_t i=0;i<pairs.size();i++)for(size_t j=0;j<i;j++)for(size_t k=0;k<j;k++){
    auto a=pairs[i],b=pairs[j],c=pairs[k];P chosen=a.pts|b.pts|c.pts;if(std::popcount(chosen)!=6)continue;
    const int mid=add(add(std::countr_zero(a.pts),std::countr_zero(b.pts)),std::countr_zero(c.pts));if(mid/3)continue;
    auto s=a.validA&b.validA&c.validA;if(s.none())continue;auto old=boards;e3={a.pts,b.pts,c.pts};makeB(S^chosen,s);if(boards>old)sets++;
  }
 }
};
int main(){std::ios::sync_with_stdio(false);int i,m;P h;while(std::cin>>i>>h>>m){Count c;c.orbit=i;c.compute(h);}}
