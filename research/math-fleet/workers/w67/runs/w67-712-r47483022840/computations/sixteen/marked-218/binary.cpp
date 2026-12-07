#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
using Mask=unsigned;
constexpr int Max=14;
using Rows=std::array<Mask,Max>;
struct State{Rows yes{},can{};};
int pc(Mask x){return std::popcount(x);}
int first(Mask x){return std::countr_zero(x);}
void on(State& s,int i,int j){s.yes[i]|=1u<<j;s.yes[j]|=1u<<i;}
void off(State& s,int i,int j){s.can[i]&=~(1u<<j);s.can[j]&=~(1u<<i);}
struct Check{
 int n,e=0,wanted,c,inside,required;Mask O;
 std::string w;std::array<Rows,Max>L{};std::array<int,Max>deg{},low{};
 int pairBound[Max][Max]={};std::uint64_t nodes=0,solutions=0;
 Check(int order,int target,const std::string& line):n(order),wanted(target){
  std::istringstream s(line);s>>w>>c>>O>>inside;if(!s)throw std::runtime_error("flag record");
  int ix=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
   char b=w.at(ix++);if(b=='0')continue;if(b!='1')throw std::runtime_error("bit");
   e++;deg[i]++;deg[j]++;deg[k]++;
   L[i][j]|=1u<<k;L[j][i]|=1u<<k;L[i][k]|=1u<<j;L[k][i]|=1u<<j;L[j][k]|=1u<<i;L[k][j]|=1u<<i;
  }
  if(c<0||c>=n||(O>>c&1)||pc(O)!=(n==12?(inside?5:6):6))throw std::runtime_error("bad marker");
  for(Mask z=O;z;z&=z-1)if(L[c][first(z)]&O)throw std::runtime_error("nonindependent marker");
  required=wanted-e;
  for(int i=0;i<n;i++){
   int cap=n==12?(i==c?132:(O>>i&1)?135:133):((i==c||(O>>i&1))?172:171);
   if(n==12)cap=std::min(cap,e);
   low[i]=std::max(0,wanted-cap-deg[i]);
   for(int j=i+1;j<n;j++){
    const int removed=((O>>i)&1)+((O>>j)&1);
    int two=n==12?(i==c||j==c?102:removed==0?99:removed==1?101:102):
      (i==c||j==c?136:removed==0?131:removed==1?133:135);
    pairBound[i][j]=wanted-two-deg[i]-deg[j]+pc(L[i][j]);
   }
  }
 }
 void emit(const Rows& Y){
  int p=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   int count=n-j-1;std::cout.write(w.data()+p,count);p+=count;std::cout<<((Y[i]>>j)&1);
  }
  std::cout<<' '<<c<<' '<<(O|(inside?(1u<<n):0))<<' '<<(n==12)<<'\n';solutions++;
 }
 void visit(State s){nodes++;
  for(;;){
   bool changed=false;int used=0,possible=0;int minimum[Max]={},upper[Max]={};
   for(int i=0;i<n;i++){if(s.yes[i]&~s.can[i])return;upper[i]=pc(s.can[i]);minimum[i]=std::max(low[i],pc(s.yes[i]));used+=pc(s.yes[i]);possible+=upper[i];}
   if(used>2*required||possible<2*required)return;
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
    int chosen=(s.yes[i]>>j)&1,cap=pairBound[i][j]+chosen;
    minimum[i]=std::max(minimum[i],cap-upper[j]);minimum[j]=std::max(minimum[j],cap-upper[i]);
    if((s.can[i]>>j&1)&&(s.yes[i]&s.yes[j]&L[i][j])){
     if(chosen)return;off(s,i,j);changed=true;
    }
   }
   if(changed)continue;
   int minsum=0;
   for(int i=0;i<n;i++){if(minimum[i]>upper[i])return;minsum+=minimum[i];}
   if(minsum>2*required)return;
   int slack=2*required-minsum;
   for(int i=0;i<n;i++)if(pc(s.yes[i])>=minimum[i]+slack){
    for(Mask z=s.can[i]&~s.yes[i];z;z&=z-1){off(s,i,first(z));changed=true;}
   }
   if(changed)continue;
   // A pair-disjoint collection of still available ordinary triangles
   // consumes at least one available but excluded pair per member.
   int budget=possible/2-required;
   Rows available=s.can;
   for(int i=0;i<n;i++)for(Mask row=available[i]&~((2u<<i)-1);row;row&=row-1){
    int j=first(row);if(!(available[i]>>j&1))continue;
    Mask common=available[i]&available[j]&L[i][j]&~((2u<<j)-1);if(!common)continue;
    int k=first(common);if(--budget<0)return;
    available[i]&=~((1u<<j)|(1u<<k));available[j]&=~((1u<<i)|(1u<<k));available[k]&=~((1u<<i)|(1u<<j));
   }
   if(used==possible){emit(s.yes);return;}
   if(used==2*required){s.can=s.yes;continue;}
   if(possible==2*required){s.yes=s.can;continue;}
   for(int i=0;i<n;i++)if(minimum[i]==upper[i])for(Mask z=s.can[i]&~s.yes[i];z;z&=z-1){on(s,i,first(z));changed=true;}
   if(!changed)break;
  }
  int bi=-1,bj=-1,score=-1;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if((s.can[i]&~s.yes[i])>>j&1){
   int r=3*pc(L[i][j]&s.can[i]&s.can[j])+2*n-pc(s.can[i])-pc(s.can[j])+low[i]+low[j];
   if(r>score){bi=i;bj=j;score=r;}
  }
  if(bi<0)throw std::runtime_error("missing branch");
  State hold=s;off(hold,bi,bj);visit(hold);on(s,bi,bj);visit(s);
 }
 void run(){State s{};for(int i=0;i<n;i++)s.can[i]=((1u<<n)-1)^(1u<<i);
  if(inside)for(Mask z=O;z;z&=z-1)off(s,c,first(z));visit(s);}
};
int main(int argc,char**argv){
 if(argc!=3)return 2;int n=std::stoi(argv[1]),e=std::stoi(argv[2]);std::string l;
 std::uint64_t flags=0,nodes=0,hits=0;while(std::getline(std::cin,l)){Check f(n,e,l);f.run();flags++;nodes+=f.nodes;hits+=f.solutions;}
 std::cerr<<"flags="<<flags<<" binary_nodes="<<nodes<<" extensions="<<hits<<"\n";
}
