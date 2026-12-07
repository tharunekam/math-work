#define W248_BOREL_LIBRARY
#include "borel-chart-census.cpp"
#include <fstream>
#include <limits>

using Key=std::uint64_t;
template<typename T> void jsonArray(const std::vector<T>& values){
 std::cout<<"[";for(std::size_t i=0;i<values.size();i++){if(i)std::cout<<",";std::cout<<values[i];}std::cout<<"]";
}
int main(int argc,char** argv){
 if(argc!=6){std::cerr<<"usage: chart-shard n cutoff shard-index shard-count tail-file\n";return 2;}
 const int n=std::stoi(argv[1]),M=std::stoi(argv[2]),index=std::stoi(argv[3]),count=std::stoi(argv[4]);
 if(n<3||n>2048||M<0||M>50||index<0||index>=count||count<1){std::cerr<<"outside verified range\n";return 2;}
 const auto mod=[n](int a){return (a%n+n)%n;};
 const auto id=[n](int a,int b,int c,int d)->Key{return ((Key(a)*n+b)*n+c)*n+d;};
 const auto key=[&](int a,int b,int c,int d)->Key{return std::min(id(a,b,c,d),id(mod(-a),mod(-b),mod(-c),mod(-d)));};
 std::vector<int> units,inv(n),pure(n,-1),rotated(n,-1);
 for(int u=1;u<n;u++)if(std::gcd(u,n)==1){
  int a=u,b=n,k=1,l=0;while(b){int r=a/b,aa=a-r*b,kk=k-r*l;a=b;b=aa;k=l;l=kk;}
  inv[u]=mod(k);if(u<=n-u)units.push_back(u);
 }
 Oracle oracle(n,M);std::vector<std::uint64_t> hist(M+1);
 std::uint64_t pairs=0,missing=0,total=0;int charts=0,orbits=0,covered=0;
 std::ofstream out(argv[5],std::ios::binary);out.exceptions(std::ios::badbit|std::ios::failbit);
 auto write=[&](Key value){char bytes[8];for(int i=0;i<8;i++){bytes[i]=char(value&255);value>>=8;}out.write(bytes,8);missing++;};
 std::vector<Mat> queue={{1,0,0,1}};std::set<int> generated={oracle.line(1,0)},seen;
 for(std::size_t i=0;i<queue.size();i++){
  const auto [a,b,c,d]=queue[i];const int first=oracle.line(a,c),second=oracle.line(a,-c);
  if(!seen.count(first)){
   if(seen.count(second))throw std::runtime_error("reflection overlap");seen.insert(first);seen.insert(second);
   if(orbits++%count==index){
    const int orbit=first==second?1:2;covered+=orbit;charts++;
    std::vector<std::uint8_t> tab;auto info=oracle.counts(queue[i],nullptr,nullptr,&tab);pairs+=info[0];
    if(a==1&&b==0&&c==0&&d==1)for(int k=0;k<n;k++)if(tab[k]<=M)pure[k]=tab[k];
    if(a==0&&b==n-1&&c==1&&d==0)for(int k=0;k<n;k++)if(tab[k]<=M)rotated[k]=tab[k];
    std::size_t slot=0;
    for(int u:units){
     const int v=mod(a*inv[u]),w=mod(c*inv[u]);int y=mod(b*u),t=mod(d*u);
     for(int k=0;k<n;k++,slot++){
      const int h=tab[slot];if(h<=M)hist[h]+=orbit;else{
       write(key(v,y,w,t));if(orbit==2)write(key(v,mod(-y),mod(-w),t));
      }
      y+=a;if(y>=n)y-=n;t+=c;if(t>=n)t-=n;
     }
    }
    total+=std::uint64_t(orbit)*tab.size();
   }
  }
  for(Mat B:{Mat{-c,-d,a,b},Mat{a+c,b+d,c,d},Mat{a-c,b-d,c,d}}){
   for(int& x:B)x=mod(x);if(generated.insert(oracle.line(B[0],B[2])).second)queue.push_back(B);
  }
 }
 out.close();
 if(generated!=seen||std::accumulate(hist.begin(),hist.end(),std::uint64_t(0))+missing!=total)throw std::runtime_error("incomplete shard");
 std::cout<<"{\"n\":"<<n<<",\"M\":"<<M<<",\"index\":"<<index<<",\"shards\":"<<count<<",\"allDirections\":"<<seen.size()<<",\"coveredDirections\":"<<covered<<",\"allOrbits\":"<<orbits<<",\"charts\":"<<charts<<",\"pairs\":"<<pairs<<",\"missing\":"<<missing<<",\"total\":"<<total<<",\"hist\":";
 jsonArray(hist);std::cout<<",\"pure\":";jsonArray(pure);std::cout<<",\"rotated\":";jsonArray(rotated);std::cout<<"}\n";
}
