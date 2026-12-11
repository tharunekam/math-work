#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
#include <algorithm>
using A=std::array<int,10>;using V=std::vector<int>;
int main(){std::vector<V>P[3];std::ifstream f("primary-sets.tsv");std::string line;while(std::getline(f,line)){std::istringstream s(line);int d;std::string tag;if(!(s>>d>>tag)||tag!="max")continue;V v;int x;while(s>>x)v.push_back(x);assert(v.size()==d);P[d==6?0:d==10?1:2].push_back(v);}assert(P[0].size()==103&&P[1].size()==197&&P[2].size()==183);int best=720,bestjoint=720;long long checks=0;auto freq=[](V const&v){A h{};for(int x:v)h[x]++;return h;};auto charge=[](A const&h,int s){int z=0;for(int t=0;t+s<9;t++)z+=h[t]*(6/((12-s-t)/4));return z;};for(auto&a:P[0])for(auto&b:P[1]){A hab{};for(int x:a)for(int y:b)hab[std::min(9,x+y)]++;auto ha=freq(a),hb=freq(b);for(auto&c:P[2]){auto hc=freq(c);int g=0,ab=0,ac=0,bc=0;for(int s=0;s<9;s++)if(hab[s]){ab=std::max(ab,charge(hc,s));for(int t=0;t<9-s;t++)g+=hab[s]*hc[t];}for(int x:a)for(int z:c)if(x+z<9)ac=std::max(ac,charge(hb,x+z));for(int y:b)for(int z:c)if(y+z<9)bc=std::max(bc,charge(ha,y+z));int joint=g-(5*ab+2*ac+6*bc+12)/6;bestjoint=std::min(bestjoint,joint);best=std::min(best,std::max(192,joint));checks++;}}std::cout<<"checks "<<checks<<" joint "<<bestjoint<<" combined "<<best<<'\n';}
