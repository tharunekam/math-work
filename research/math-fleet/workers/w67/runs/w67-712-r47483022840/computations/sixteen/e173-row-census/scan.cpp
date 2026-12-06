#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <vector>
constexpr int N=13;
using Mask=unsigned;
using Rows=std::array<Mask,N>;
using Domains=std::array<std::vector<Mask>,N>;
int forks(Mask m){int k=std::popcount(m);return k*(k-1)/2;}
struct Case{
 std::array<Rows,N> link{};
 Domains legal,initial;
 std::array<int,N> caps{},order{};
 int slack=-97;std::uint64_t nodes=0,count=0,limit;
 Case(std::string word,Rows witness,std::uint64_t limit):limit(limit){
  int at=0;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++){
   if(word.at(at++)=='0')continue;
   link[i][j]|=1u<<k;link[i][k]|=1u<<j;link[j][i]|=1u<<k;link[j][k]|=1u<<i;link[k][i]|=1u<<j;link[k][j]|=1u<<i;
  }
  for(int i=0;i<N;i++){
   legal[i].push_back(0);
   for(int j=0;j<N;j++)if(i!=j){
    auto& d=legal[i];int end=d.size();
    for(int k=0;k<end;k++)if(!(link[i][j]&d[k]))d.push_back(d[k]|(1u<<j));
   }
   for(auto r:legal[i])caps[i]=std::max(caps[i],forks(r));
   slack+=caps[i];
  }
  for(int i=0;i<N;i++)for(auto r:legal[i])if(caps[i]<=forks(r)+slack)initial[i].push_back(r);
  Domains work=initial;Mask pending=(1u<<N)-1;int need=97;
  for(int t=0;t<N;t++){
   int idx=-1,minopts=100000,maxcaps[N]={},upper=0;
   for(int i=0;i<N;i++)if(pending>>i&1){
    for(auto row:work[i])maxcaps[i]=std::max(maxcaps[i],forks(row));
    upper+=maxcaps[i];
   }
   for(int i=0;i<N;i++)if(pending>>i&1){
    int opts=0;for(auto row:work[i])opts+=upper-maxcaps[i]+forks(row)>=need;
    if(opts<minopts){minopts=opts;idx=i;}
   }
   order[t]=idx;pending^=1u<<idx;need-=forks(witness[idx]);
   for(int j=0;j<N;j++)if(witness[idx]>>j&1)
     std::erase_if(work[j],[=](auto r){return r>>idx&1;});
  }
 }
 void visit(int k,const Domains& ds,int need){
  if(++nodes>limit)return;
  if(k==N){count+=need<=0;return;}
  int upper=0;for(int t=k;t<N;t++){int best=0;for(auto r:ds[order[t]])best=std::max(best,forks(r));upper+=best;}
  if(upper<need)return;
  int i=order[k];
  for(auto r:ds[i]){
    if(nodes>limit)return;
    Domains next=ds;
    for(int t=k+1;t<N;t++){int j=order[t];if(r>>j&1)std::erase_if(next[j],[=](auto s){return s>>i&1;});}
    visit(k+1,next,need-forks(r));
  }
 }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;
 std::vector<Rows> witness(1461);std::vector<int> counts(1461);
 std::ifstream rows(argv[2]);std::string line;while(std::getline(rows,line)){
  std::istringstream in(line);int ix;in>>ix;++counts.at(ix);for(auto&r:witness.at(ix))in>>r;
 }
 std::ifstream words(argv[1]);int ix=0;auto limit=std::stoull(argv[3]);
 std::cout<<"index\tslack\tnodes\tfound\tcomplete\torder\n";
 while(std::getline(words,line)){
  Case c(line,witness.at(ix),limit);c.visit(0,c.initial,97);
  if(c.nodes<=limit&&c.count!=counts[ix])throw std::runtime_error("roster mismatch");
  std::cout<<ix++<<'\t'<<c.slack<<'\t'<<c.nodes<<'\t'<<c.count<<'\t'<<(c.nodes<=limit)<<'\t';
  for(int t=0;t<N;t++)std::cout<<(t?",":"")<<c.order[t];std::cout<<'\n';
 }
 return 0;
}
