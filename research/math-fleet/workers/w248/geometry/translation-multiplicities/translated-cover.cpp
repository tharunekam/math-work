#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

void solve(int n,int shift){
 const int size=n*n;
 std::vector<std::uint8_t> dist(size,255),allowed(n);
 std::vector<int> queue;queue.reserve(size);
 int rows=0;
 for(int c=0;c<n;c++)allowed[c]=std::gcd(c-shift,n)==1;
 for(int c=0;c<n;c++)for(int d=0;d<n;d++)if(std::gcd(std::gcd(c,d),n)==1){
  ++rows;
  if(allowed[c]){queue.push_back(c*n+d);dist[c*n+d]=0;}
 }
 const auto endZero=queue.size();
 auto md=[n](int x){return x<0?x+n:x>=n?x-n:x;};
 for(std::size_t i=0;i<queue.size();i++){
  const auto key=queue[i];int c=key/n,d=key%n,z=dist[key];
  const int next[]={c*n+md(d+c),c*n+md(d-c),d*n+md(-c),md(-d)*n+c};
  for(auto v:next)if(dist[v]==255){dist[v]=z+1;queue.push_back(v);}
 }
 if(static_cast<int>(queue.size())!=rows)throw std::logic_error("primitive row traversal incomplete");
 auto last=queue.back();
 std::cout<<"{\"n\":"<<n<<",\"shift\":"<<shift<<",\"primitiveRows\":"<<rows
 <<",\"eligibleRows\":"<<endZero<<",\"coverRadius\":"<<int(dist[last])
 <<",\"maximizingRow\":["<<last/n<<','<<last%n<<"]}"<<std::endl;
}
int main(int argc,char**argv){
 for(int j=1;j<argc;j++){int n=std::stoi(argv[j]);for(int d=1;d<=n;d++)if(n%d==0)solve(n,d%n);}
}
