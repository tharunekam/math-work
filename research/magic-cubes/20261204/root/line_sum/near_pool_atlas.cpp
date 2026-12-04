#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 if(argc!=3)return 2;int H=atoi(argv[2]);if(H<2||H>9000)return 2;
 unordered_map<uint64_t,int> targets;ifstream in(argv[1]);uint64_t d;while(in>>d)targets[d]=0;
 int M=3*H*H;vector<uint16_t> cf(M+1,1);
 for(int p=2;1LL*p*p*p<=M;p++){bool pr=true;for(int q=2;q*q<=p;q++)if(p%q==0)pr=false;if(!pr)continue;
 for(long long k=1LL*p*p*p;k<=M;k*=1LL*p*p*p){for(long long j=k;j<=M;j+=k)cf[j]*=p;if(k>M/(1LL*p*p*p))break;}}
 long long prim=0,hits[2]{};
 for(int y=2;y<=H;y++)for(int x=1;x<y;x++)if(gcd(x,y)==1){prim++;
 for(int side=0;side<2;side++){int u=y+(side?-x:x),v=y*y+(side?x:-x)*y+x*x,s=cf[u]*cf[v];
 if(u%3==0){int w=u,e=0;while(w%3==0){w/=3;e++;}if(e%3==2)s*=3;}
 uint64_t t=uint64_t(u)*v,c=(uint64_t)s*s*s;if(t%c)return 3;uint64_t d=t/c;
 if(targets.count(d)){cout<<d<<' '<<side<<' '<<x<<' '<<y<<' '<<s<<'\n';hits[side]++;}
 }}
 cerr<<"height "<<H<<" primitive_pairs "<<prim<<" target_classes "<<targets.size()<<" sum_points "<<hits[0]<<" difference_points "<<hits[1]<<'\n';
}
