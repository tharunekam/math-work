#include <array>
#include <cstdint>
#include <iostream>
using Row = std::uint32_t;
int main() {
 for (unsigned n : {3u,5u,7u}) {
  const unsigned pairs=n*(n-1)/2;
  unsigned regular=0, circSquare=0, rigid=0, cf=0, maxDegree=0;
  for (std::uint32_t mask=0;mask<(Row(1)<<pairs);++mask) {
   std::array<Row,7> row{};unsigned ix=0;
   for(unsigned i=0;i<n;i++)for(unsigned j=i+1;j<n;j++,ix++)
    if((mask>>ix)&1u){row[i]|=1u<<j;row[j]|=1u<<i;}
   const unsigned k=__builtin_popcount(row[0]);bool isRegular=true;
   for(unsigned i=1;i<n;i++)isRegular&=(unsigned(__builtin_popcount(row[i]))==k);
   if(!isRegular)continue;
   regular++; bool sq=true, graph=true, noFour=true;
   for(unsigned i=0;i<n;i++)for(unsigned j=0;j<n;j++){
    unsigned a=__builtin_popcount(row[i]&row[j]);
    unsigned b=__builtin_popcount(row[(i+1)%n]&row[(j+1)%n]);
    sq&=(a==b);noFour&=(i==j || a<=1);
    graph&=(((row[i]>>j)&1u)==((row[(i+1)%n]>>((j+1)%n))&1u));
   }
   if(!sq)continue;
   circSquare++;rigid+=graph;
   if(noFour){cf++;if(k>maxDegree)maxDegree=k;}
   if(!graph || (noFour && k>2))return 1;
  }
  std::cout<<n<<" "<<regular<<" "<<circSquare<<" "<<rigid<<" "<<cf<<" "<<maxDegree<<"\n";
 }
}
