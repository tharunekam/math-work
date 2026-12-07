#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using I=__int128_t;
using L=std::int64_t;
static std::string exact(I v) {
  if(v<0)return "-"+exact(-v);
  if(!v)return "0";
  std::string a;
  while(v){a.push_back(char('0'+v%10));v/=10;}
  std::reverse(a.begin(),a.end());return a;
}
template<class T> static std::vector<T> load(std::ifstream& in,std::size_t count) {
  std::vector<T> v(count);
  in.read(reinterpret_cast<char*>(v.data()),count*sizeof(T));
  if(!in)throw std::runtime_error("short binary input");
  return v;
}
int main(int argc,char** argv){
  if(argc!=2)return 2;
  std::ifstream in(argv[1],std::ios::binary);
  const auto h=load<L>(in,6);
  const L n=h[0],k=h[1],fields=h[2],T=h[3],D=h[4],marginDen=h[5],width=12*k;
  const auto mass=load<L>(in,n);
  const auto Y=load<std::int32_t>(in,n*width);
  const auto weightedNeighbors=load<L>(in,n*width);
  const auto F=load<std::int32_t>(in,n*fields);
  const auto weightedFields=load<L>(in,n*fields);
  if(in.peek()!=std::ifstream::traits_type::eof())throw std::runtime_error("trailing binary input");
  const I qden=I(D)*127*127*1000000;
  for(L i=0;i<n;i++)for(L j=0;j<=i;j++){
    L edge=0,field=0;
    const auto *y=Y.data()+width*i;const auto *w=weightedNeighbors.data()+width*j;
    for(L h=0;h<width;h++)edge+=L(y[h])*w[h];
    const auto *f=F.data()+fields*i;const auto *g=weightedFields.data()+fields*j;
    for(L h=0;h<fields;h++)field+=L(f[h])*g[h];
    const I massDen=I(4)*T*mass[i]*mass[j];
    const I denominator=massDen*qden;
    const I numerator=(massDen-I(25)*edge)*qden-massDen*field;
    if(i==j||numerator<=denominator/marginDen)
      std::cout<<i<<' '<<j<<' '<<exact(numerator)<<' '<<exact(denominator)<<'\n';
  }
}
