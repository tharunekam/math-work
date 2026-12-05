#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <limits>

using Integer = std::int64_t;
using Row = std::array<Integer,100>;

class DigitTable {
  std::array<int,100000> ordinary{}, padded{};
public:
  DigitTable(){
    ordinary[0]=1;
    for(int x=1;x<100000;x++)ordinary[x]=ordinary[x/10]*(x%10);
    for(int x=10000;x<100000;x++)padded[x]=ordinary[x];
  }
  int operator()(int x)const{return x<100000?ordinary[x]:ordinary[x/100000]*padded[x%100000];}
};

class Rank {
  std::vector<std::uint64_t> bits;
  std::vector<int> count;
  int lo;
public:
  Rank(const std::vector<int>& values,int first,int last):lo(values[first]){
    bits.resize((values[last-1]-lo)/64+1);count.resize(bits.size()+1);
    for(int i=first;i<last;i++){int v=values[i]-lo;bits[v/64]|=std::uint64_t(1)<<(v%64);}
    for(std::size_t i=0;i<bits.size();i++)count[i+1]=count[i]+__builtin_popcountll(bits[i]);
  }
  int before(int x)const{
    int i=x-lo,b=i%64;
    return count[i/64]+__builtin_popcountll(bits[i/64]&((std::uint64_t(1)<<b)-1));
  }
};

int main(int argc,char**argv){
  if(argc!=4)return 2;
  const int y=std::stoi(argv[1]);
  std::ifstream budget(argv[2]);
  std::ofstream output(argv[3]);
  std::vector<int> positions;int n;
  while(std::cin>>n)positions.push_back(n);
  if(positions.empty())return 0;
  std::vector<std::pair<int,Integer>> splits;int cut,band;Integer allowance;
  while(budget>>cut>>band>>allowance)if(band==y && cut>=10000)splits.emplace_back(cut,allowance);
  if(splits.empty())return 3;
  DigitTable prod;
  std::array<Row,100> weights{};
  std::array<Integer,100> cap{};
  constexpr Integer scale=31381059609LL; // 9^11, nine leading and two trailing places
  for(int r=0;r<100;r++){
    int pad=(r/10)*(r%10);
    if(r%2)cap[r]=std::min(scale*8/9,scale*pad/81);
    else{
      int best=0;
      for(int s=0;s<100;s++)if(2*s%100==r)
        best=std::max(best,(8+(2*s)/100)*pad+4*(s/10)*(s%10));
      cap[r]=std::min(scale*88/81,scale*best/729);
    }
    for(int q=0;q<100;q++)for(int s=0;s<100;s++)if(q*s%100==r)
      weights[r][q]=std::max(weights[r][q],Integer((s/10)*(s%10)));
  }
  long long remaining=0, hardpoints=0;
  for(int first=0;first<int(positions.size());){
    int last=first+1;
    while(last<int(positions.size()) && last-first<6000 && positions[last]-positions[first]<1000000)last++;
    int size=last-first,lo=positions[first],hi=positions[last-1],width=hi-lo;
    Rank rank(positions,first,last);
    std::vector<Row> diff(size);
    std::vector<std::array<std::uint64_t,2>> unresolved(size,{std::uint64_t(-1),(std::uint64_t(1)<<36)-1});
    int previous=1;
    for(auto [limit,threshold]:splits){
      for(int q=previous;q<limit;q++){
        int m=q%100,head=prod(lo/q);
        diff[0][m]+=head;
        if(width/q>size){
          for(int i=1;i<size;i++){int next=prod(positions[first+i]/q);diff[i][m]+=next-head;head=next;}
        }else{
          int v=lo/q+1;
          for(int x=v*q;x<=hi;x+=q,v++)diff[rank.before(x)][m]+=prod(v)-prod(v-1);
        }
      }
      previous=limit;
      Row current{};
      for(int i=0;i<size;i++){
        for(int j=0;j<100;j++)current[j]+=diff[i][j];
        for(int r=0;r<100;r++){
          auto bit=std::uint64_t(1)<<(r%64);auto &mask=unresolved[i][r/64];
          if(!(mask&bit))continue;
          Integer sum=0;
          for(int j=0;j<100;j++)sum+=current[j]*weights[r][j];
          int z=positions[first+i];
          Integer pair=Integer(prod(z))*weights[r][1]+Integer(prod(z/2))*weights[r][2];
          if(sum-pair+std::min(pair,cap[r])<=threshold)mask^=bit;
        }
      }
    }
    for(int i=0;i<size;i++){
      auto mask=unresolved[i];int uncovered=__builtin_popcountll(mask[0])+__builtin_popcountll(mask[1]);
      if(uncovered){remaining+=uncovered;hardpoints++;output<<positions[first+i]<<' '<<std::hex<<mask[0]<<' '<<mask[1]<<std::dec<<'\n';}
    }
    first=last;
  }
  std::cout<<y<<' '<<positions.size()<<' '<<positions.size()*100LL-remaining<<' '<<remaining<<' '<<hardpoints<<'\n';
}
