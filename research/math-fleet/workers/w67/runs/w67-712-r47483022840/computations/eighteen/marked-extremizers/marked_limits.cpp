#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using M=unsigned;
int main(int argc,char**argv){
 if(argc!=4)return 2;int n=std::stoi(argv[1]),cut=std::stoi(argv[2]);std::ifstream f(argv[3]);std::string word;
 unsigned long long groups[21]={},pervertex[21]={},nrow=0;
 while(std::getline(f,word)){
  M link[20][20]={};int at=0;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){
   if(word.at(at++)=='0')continue;int v[3]={a,b,c};for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j)link[v[i]][v[j]]|=1u<<v[3-i-j];
  }
  int peak=0,marked=0;
  for(int i=0;i<n;i++){
   std::vector<M>ind{0};int degree=0;
   for(int j=0;j<n;j++)if(i!=j){auto sz=ind.size();for(size_t k=0;k<sz;k++)if(!(ind[k]&link[i][j]))ind.push_back(ind[k]|1u<<j);}
   for(auto s:ind)degree=std::max(degree,std::popcount(s));++pervertex[degree];
   peak=std::max(peak,degree);marked+=(degree>=cut);
  }
  ++groups[peak];++nrow;if(marked)std::cout<<word<<'\n';
 }
 std::cerr<<nrow<<" classes; maxima";for(int i=0;i<=n;i++)if(groups[i])std::cerr<<" "<<i<<":"<<groups[i];
 std::cerr<<"; local";for(int i=0;i<=n;i++)if(pervertex[i])std::cerr<<" "<<i<<":"<<pervertex[i];
 std::cerr<<'\n';
}
