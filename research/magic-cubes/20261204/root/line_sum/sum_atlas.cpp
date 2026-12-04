// Primitive positive pairs (x,y) with a second distinct positive projective
// pair on the SAME rational sum-of-two-cubes twist. Never assumes equal scale.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
struct Row {uint64_t d;int x,y,s;};
int main(int argc,char**argv){
 int H=argc>1?std::atoi(argv[1]):1000;if(H<2||H>8000)return 2;
 int M=H*H;std::vector<uint16_t> cf(M+1,1);
 for(int p=2;1LL*p*p*p<=M;p++){bool pr=true;for(int j=2;j*j<=p;j++)if(p%j==0)pr=false;if(!pr)continue;
  for(long long k=1LL*p*p*p;k<=M;k*=1LL*p*p*p){for(long long j=k;j<=M;j+=k)cf[j]*=p;if(k>M/(1LL*p*p*p))break;}
 }
 std::vector<Row> r;r.reserve((size_t)H*H*31/100+H);
 for(int y=2;y<=H;y++)for(int x=1;x<y;x++)if(std::gcd(x,y)==1){
  int u=x+y,v=x*x-x*y+y*y,s=cf[u]*cf[v];
  if(u%3==0){int e=0,k=u;while(k%3==0){k/=3;e++;}if(e%3==2)s*=3;}
  uint64_t tmp=uint64_t(u)*v,sc=uint64_t(s)*s*s;if(tmp%sc)return 3;
  r.push_back({tmp/sc,x,y,s});
 }
 std::sort(r.begin(),r.end(),[](const Row&a,const Row&b){return a.d!=b.d?a.d<b.d:a.y!=b.y?a.y<b.y:a.x<b.x;});
 size_t nontriv=0,cs=0,most=0;
 for(size_t i=0;i<r.size();){size_t j=i+1;while(j<r.size()&&r[j].d==r[i].d)++j;
 if(j-i>=2){cs++;most=std::max(most,j-i);nontriv+=j-i;for(auto k=i;k<j;k++)std::cout<<r[k].d<<' '<<r[k].x<<' '<<r[k].y<<' '<<r[k].s<<'\n';}i=j;}
 std::cerr<<"height "<<H<<" primitive_pairs "<<r.size()<<" multi_classes "<<cs<<" multi_pairs "<<nontriv<<" largest_class "<<most<<'\n';
}
