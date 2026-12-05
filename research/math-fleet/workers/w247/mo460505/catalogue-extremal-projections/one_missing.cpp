#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using Mask=unsigned __int128;constexpr Mask bit(int i){return Mask(1)<<i;}
constexpr Mask universe=bit(66)-1;int count(Mask m){return std::popcount((unsigned long long)m)+std::popcount((unsigned long long)(m>>64));}
int first(Mask m){return (unsigned long long)m?std::countr_zero((unsigned long long)m):64+std::countr_zero((unsigned long long)(m>>64));}
using Triple=std::array<int,3>;std::vector<Mask> blocks;
int pairId[66][66];std::array<int,9> ignored;std::array<Triple,3> gaps;std::ofstream output;
unsigned long long nodes=0,hits=0;int design=0;
void search(Mask chosen,Mask omitted,int ng,int limit){
 nodes++;int n=count(chosen);if(n>13||(chosen&omitted))return;
 Mask blocked=omitted;std::array<int,143> needs{};int nn=0;
 for(int i=0;i<143;i++){
  Mask b=blocks[i];int hit=count(chosen&b);if(hit>3)return;
  if(hit==3)blocked|=b&~chosen;
  if(hit==2&&std::find(ignored.begin(),ignored.begin()+3*ng,i)==ignored.begin()+3*ng)needs[nn++]=i;
 }
 if(count(universe&~blocked)<13)return;
 if(!nn){
  if(n==13){hits++;output<<design<<' '<<26-ng;for(int i=0;i<66;i++)if(chosen&bit(i))output<<' '<<i;for(int i=0;i<ng;i++)for(int v:gaps[i])output<<' '<<v;output<<'\n';return;}
  Mask available=universe&~(chosen|blocked);while(available){Mask v=available&-available;search(chosen|v,blocked,ng,limit);blocked|=v;available^=v;}return;
 }
 int best=-1,small=7;Mask extend=0;
 for(int j=0;j<nn;j++){int i=needs[j];Mask opts=blocks[i]&~(blocked|chosen);int k=count(opts);if(k<small){small=k;best=i;extend=opts;}}
 Mask baseBlocked=blocked;
 if(n<13)while(extend){Mask v=extend&-extend;search(chosen|v,blocked,ng,limit);blocked|=v;extend^=v;}
 if(ng==limit)return;
 Mask ab=chosen&blocks[best];int a=first(ab),b=first(ab^bit(a));
 // In a completed Steiner triple system the current pair must have a third.
 // If it is outside its catalogue line, all three physical catalogue lines
 // through the pairs of that triangle must be precisely two-secants.
 Mask candidates=universe&~(baseBlocked|blocks[best]);
 if(n==13)candidates&=chosen;
 while(candidates){
  int z=first(candidates);candidates^=bit(z);Mask triangle=ab|bit(z),more=chosen|bit(z),out=baseBlocked;
  std::array<int,3> bad={best,pairId[a][z],pairId[b][z]};bool ok=true;
  for(int u:bad){if(std::find(ignored.begin(),ignored.begin()+3*ng,u)!=ignored.begin()+3*ng||count(more&blocks[u])!=2){ok=false;break;}out|=blocks[u]&~triangle;}
  if(!ok)continue;std::copy(bad.begin(),bad.end(),ignored.begin()+3*ng);gaps[ng]={a,b,z};search(more,out,ng+1,limit);
 }
}
int main(int argc,char**argv){
 if(argc!=5&&argc!=6)return 2;std::ifstream in(argv[1]);output.open(argv[2]);int limit=std::stoi(argv[3]);int only=std::stoi(argv[4]);assert(limit==1||limit==2);
 for(design=0;design<3;design++){
  blocks.clear();for(int i=0;i<143;i++){Mask mask=0;for(int j=0;j<6;j++){int x;in>>x;mask|=bit(x-1);}assert(count(mask)==6);blocks.push_back(mask);}
  if(only>=0&&design!=only)continue;
  for(auto&r:pairId)std::fill(std::begin(r),std::end(r),-1);
  std::set<Mask> blockset(blocks.begin(),blocks.end());
  for(int i=0;i<143;i++)for(int x=0;x<66;x++)if(blocks[i]&bit(x))for(int y=0;y<x;y++)if(blocks[i]&bit(y)){assert(pairId[x][y]==-1);pairId[x][y]=pairId[y][x]=i;}
  for(int x=0;x<66;x++)for(int y=0;y<x;y++)assert(pairId[x][y]>=0);
  auto mv=[](int x){return x==0?0:1+13*((x-1)/13)+(x-1+1)%13;};
  auto shift=[&](Mask m){Mask res=0;while(m){int i=first(m);m^=bit(i);res|=bit(mv(i));}return res;};
  for(auto u:blocks){if(!blockset.contains(shift(u))){std::cerr<<"permutation is not a verified automorphism\n";return 3;}}
  if(argc==6){
   std::ifstream control(argv[5]);int d,n;control>>d>>n;if(d!=design)continue;assert(n==23);
   Mask expected=0, chosen=0,omitted=0;for(int u=0;u<13;u++){int v;control>>v;expected|=bit(v);}int idx=0;
   for(int u=0;u<3;u++){int a,b,c;control>>a>>b>>c;gaps[u]={a,b,c};Mask tri=bit(a)|bit(b)|bit(c);chosen|=tri;
    for(int block:std::array<int,3>{pairId[a][b],pairId[b][c],pairId[a][c]}){assert(count(blocks[block]&expected)==2);ignored[idx++]=block;omitted|=blocks[block]&~tri;}}
   assert(!(expected&omitted));search(chosen,omitted,3,3);output.flush();std::cout<<"positive control design "<<design+1<<" nodes "<<nodes<<" hits "<<hits<<'\n';continue;
  }
  int seen=0;hits=nodes=0;
  for(int a=0;a<66;a++)for(int b=a+1;b<66;b++)for(int c=b+1;c<66;c++){
   Mask tri=bit(a)|bit(b)|bit(c);if(blocks[pairId[a][b]]&bit(c))continue;
   Mask t=tri;bool representative=true;for(int j=1;j<13;j++){t=shift(t);if(t<tri){representative=false;break;}}if(!representative)continue;
   seen++;ignored[0]=pairId[a][b];ignored[1]=pairId[a][c];ignored[2]=pairId[b][c];gaps[0]={a,b,c};
   search(tri,(blocks[ignored[0]]|blocks[ignored[1]]|blocks[ignored[2]])&~tri,1,limit);
   if(seen%400==0)std::cerr<<"design "<<design+1<<" seed "<<seen<<" nodes "<<nodes<<" hits "<<hits<<"\n";
  }
  std::cout<<"design "<<design+1<<" budget "<<limit<<" orbit representatives "<<seen<<" nodes "<<nodes<<" hits "<<hits<<'\n'<<std::flush;
 }
}
