#include <cstdint>
#include <array>
#include <bit>
#include <iostream>
#include <vector>
#include <sstream>
using namespace std;
using Bits=unsigned __int128;
int count(Bits x){return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
int main(){
 string line;int id=0;while(getline(cin,line)){istringstream in(line);int multiplicity,t;in>>multiplicity;vector<int> O;int u=0;while(in>>t){O.push_back(t);u|=t;}
 array<int,512> index{};int nt=0;for(int j=1;j<=u;j++)if((j&u)==j&&popcount(unsigned(j))==4)index[j]=nt++;
 vector<Bits> boundaries;for(int f=0;f<=u;f++)if((f&u)==f&&popcount(unsigned(f))==5){Bits bd=0;for(int p=f;p;p&=p-1)bd|=Bits(1)<<index[f^(p&-p)];boundaries.push_back(bd);}
 Bits target=0;for(int t:O)target|=Bits(1)<<index[t];
 array<long long,7> hits{};auto search=[&](auto self,int k,int start,Bits rest)->void{auto cost=k+count(rest);if(cost>12+4*(6-k))return;if(cost<=12)hits[k]++;if(k==6)return;for(int j=start;j<int(boundaries.size());j++)self(self,k+1,j+1,rest^boundaries[j]);};search(search,0,0,target);cout<<id++<<" "<<popcount(unsigned(u));for(auto c:hits)cout<<" "<<c;cout<<"\n";
 }}
