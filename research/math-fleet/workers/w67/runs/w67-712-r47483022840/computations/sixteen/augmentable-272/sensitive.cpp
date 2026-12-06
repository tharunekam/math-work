#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using M=unsigned;
constexpr int N=15;
constexpr M full=(1u<<N)-1;
struct Scan{
 std::array<std::array<M,N>,N> link{};
 int index[N][N][N]={};
 std::array<int,455> peak{};
 std::array<M,455> centers{};
 std::array<int,N> alpha{};
 std::uint64_t rows=0;
 explicit Scan(const std::string& word){
  int at=0,deg=0;
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++,at++){
   const int v[3]={i,j,k};
   for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b)index[v[a]][v[b]][v[3-a-b]]=at;
   if(word.at(at)=='0')continue;++deg;
   for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b)link[v[a]][v[b]]|=1u<<v[3-a-b];
  }
  if(at!=int(word.size())||deg!=273)throw std::runtime_error("not E273");
 }
 void walk(int i,M remaining,M chosen){
  int size=std::popcount(chosen);
  alpha[i]=std::max(alpha[i],size);
  if(size>=7){
   ++rows;
   for(M p=full&~(chosen|(1u<<i));p;p&=p-1){
    int j=std::countr_zero(p);M neigh=chosen&link[i][j];
    if(!std::has_single_bit(neigh))continue;
    int k=std::countr_zero(neigh),at=index[i][j][k];
    peak[at]=std::max(peak[at],size+1);centers[at]|=1u<<i;
   }
  }
  if(size+std::popcount(remaining)<7)return;
  while(remaining){
   int j=std::countr_zero(remaining);remaining&=remaining-1;
   walk(i,remaining&~link[i][j],chosen|(1u<<j));
  }
 }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;
 std::ifstream words(argv[1]);std::ofstream log(argv[2]);std::ofstream candidates(argv[3]);
 int ix=0;std::string word;log<<"parent\tindependent_rows_at_least_seven\tlocal_maximum\tsensitive_deletions\n";
 while(std::getline(words,word)){
  Scan s(word);for(int i=0;i<N;i++)s.walk(i,full^(1u<<i),0);
  int hits=0;
  for(int t=0;t<455;t++)if(s.centers[t]){
   if(word[t]!='1')throw std::runtime_error("wrong removed edge");word[t]='0';std::cout<<word<<'\n';word[t]='1';
   candidates<<ix<<'\t'<<t<<'\t'<<s.centers[t]<<'\t'<<s.peak[t]<<'\n';++hits;
  }
  log<<ix++<<'\t'<<s.rows<<'\t'<<*std::max_element(s.alpha.begin(),s.alpha.end())<<'\t'<<hits<<'\n';
 }
}
