#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
using V=std::vector<int>;
int main(){std::vector<V> p[3];std::ifstream f("audit-sets.tsv");std::string line;while(std::getline(f,line)){std::istringstream s(line);int d;std::string tag;if(!(s>>d>>tag)||tag!="max")continue;V v;int x;while(s>>x)v.push_back(x);assert(v.size()==d);p[d==6?0:d==10?1:2].push_back(v);}assert(p[0].size()==103&&p[1].size()==197&&p[2].size()==183);
 int best=720;long long checks=0;for(auto&a:p[0])for(auto&b:p[1])for(auto&c:p[2]){int ab[6][10]{},ac[6][12]{},bc[10][12]{},g=0;for(int i=0;i<6;i++)for(int j=0;j<10;j++)for(int k=0;k<12;k++){int r=9-a[i]-b[j]-c[k];if(r<=0)continue;g++;int w=r<=4?6:r<=8?3:2;ab[i][j]+=w;ac[i][k]+=w;bc[j][k]+=w;}int m1=0,m2=0,m3=0;for(auto&r:ab)for(int x:r)m1=std::max(m1,x);for(auto&r:ac)for(int x:r)m2=std::max(m2,x);for(auto&r:bc)for(int x:r)m3=std::max(m3,x);best=std::min(best,g-(5*m1+2*m2+6*m3+12)/6);checks++;}std::cout<<"checks "<<checks<<" joint "<<best<<'\n';assert(checks==3713253&&best==194);}
