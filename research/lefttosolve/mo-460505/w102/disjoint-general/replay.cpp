#include <iostream>
#include <cmath>
#include <algorithm>
#include <cstdint>
#include <cassert>
using namespace std;using I=__int128_t;using L=long long;
// Independently find nonpositive integer intervals by monotone bisections.
pair<L,L> nonpos(I a,I b,I c,L l,L r){
 auto f=[&](L x){return a*x*x+b*x+c;};
 L x=clamp((L)(-b/(2*a)),l,r);if(x<r&&f(x+1)<f(x))++x;
 if(f(x)>0)return {1,0};L u=l,v=x;
 while(u<v){L m=u+(v-u)/2;if(f(m)<=0)v=m;else u=m+1;}L first=u;
 u=x;v=r;while(u<v){L m=u+(v-u+1)/2;if(f(m)<=0)u=m;else v=m-1;}
 return {first,u};
}
I exactsqrt(I x){I y=(I)sqrtl((long double)x);while(y*y>x)--y;while((y+1)*(y+1)<=x)++y;return y;}
int main(int argc,char**argv){L K=argc>1?stoll(argv[1]):500;assert(K<=1000);L tested=0,squares=0,integral=0,roots=0;
 for(L k=5;k<=K;++k){I c=k*(k-1),h=(k-1)*(k-1),d=k*h,N=k+1;L top=d*(k+2)/(k+1);
 auto [l,u]=nonpos(N*N,-d*(N+1)*(N+1)+c*N,d*h*(N+1)*(N+1),c,top);if(l>u)continue;
 auto [p,q]=nonpos(1,-d,d*h,l,u);
 auto scan=[&](L lo,L hi){for(L j=lo;j<=hi;++j){++tested;I A=d*(j-h),D=I(j)*j-A,B=2*A-j*c;assert(D>0&&D*N*N<=B*N+A);
 // Every positive integral root makes (2Dn-B)^2 equal to this discriminant.
 I delta=B*B+4*D*A;I z=exactsqrt(delta);if(z*z!=delta)continue;++squares;
 if((B+z)%(2*D))continue;++integral;I n=(B+z)/(2*D);assert(n>=N&&D*n*n==B*n+A);
 if(n*j%c)continue;I t=1+n*j/c,m=(k-1)*n+k,s=n+1;assert(k*n*t*t+k*(1-m*s)*t+(k-1)*m*s*s==0);++roots;cout<<"root "<<k<<" "<<(L)n<<" "<<(L)t<<"\n";}};
 if(p<=q){scan(l,p-1);scan(q+1,u);}else scan(l,u);
 if(k%100==0)cout<<k<<" tested="<<tested<<" squares="<<squares<<" integral="<<integral<<" roots="<<roots<<endl;
 }cout<<"K="<<K<<" tested="<<tested<<" squares="<<squares<<" integral="<<integral<<" roots="<<roots<<endl;
}
