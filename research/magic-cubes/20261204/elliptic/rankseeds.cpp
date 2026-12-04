#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <cstdint>
using namespace std;
struct R{long long k;unsigned short x,y,t;};
int main(int ac,char** av){int H=ac>1?atoi(av[1]):1000;int maxv=3*H*H;vector<unsigned short> part(maxv+1,1);for(long long p=2;p*p*p<=maxv;p++){bool prime=true;for(int i=2;i*i<=p;i++)if(p%i==0)prime=false;if(!prime)continue;long long p3=p*p*p;for(long long q=p3;q<=maxv;q*=p3)for(int j=q;j<=maxv;j+=q)part[j]*=p;}
vector<R> all;all.reserve(0.31*H*H);for(int y=2;y<=H;y++)for(int x=1;x<y;x++)if(gcd(x,y)==1){int u=y-x,v=y*y+x*y+x*x,t=part[u]*part[v];long long k=1LL*u*v/(1LL*t*t*t);if(k%27==0){k/=27;t*=3;}all.push_back({k,(unsigned short)x,(unsigned short)y,(unsigned short)t});}
sort(all.begin(),all.end(),[](R a,R b){return a.k<b.k;});int count=0,three=0,mx=0;long long nrect=0,ntr=0;for(int i=0,j;i<(int)all.size();i=j){j=i+1;while(j<(int)all.size()&&all[j].k==all[i].k)j++;int n=j-i;if(n>=2){count++;mx=max(mx,n);if(n>=3)three++;nrect+=n*(n-1)/2;ntr+=1LL*n*(n-1)*(n-2)/6;cout<<all[i].k<<' '<<n;for(int a=i;a<j;a++)cout<<' '<<all[a].x<<' '<<all[a].y<<' '<<all[a].t;cout<<'\n';}}cerr<<"H "<<H<<" pairs "<<all.size()<<" >=2 "<<count<<" >=3 "<<three<<" max "<<mx<<" rectangles "<<nrect<<" triples "<<ntr<<'\n';}
