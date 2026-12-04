#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <cmath>
using namespace std;using I=long long; using W=uint64_t;
struct Pt{int x,y;};
struct Prime{int p,D;vector<int> iv,square;vector<W> bits;
 int m(I z){z%=p;return z<0?z+p:z;}
 int cube(I z){return m(m(z*z)*z);}int div(I a,int b){return m(a*iv[b]);}
 Pt chord(Pt P,Pt Q,int A,int B){int s;if(P.x<0||Q.x<0)return {-1,-1};if(P.x==Q.x){if(P.y!=Q.y||P.y==0)return {-1,-1};s=div(3LL*A*m(P.x*P.x)-6*P.x+B,m(3LL*P.y*P.y));}else{s=div(Q.y-P.y,m(Q.x-P.x));}int in=m(P.y-I(s)*P.x),l=m(cube(s)-A);if(!l)return {-1,-1};int x=m(-div(3LL*m(s*s)*in+3,l)-P.x-Q.x);return{x,m(I(s)*x+in)};}
 Prime(int p,int D):p(p),D(D),iv(p),square(p),bits(p){iv[1]=1;for(int i=2;i<p;i++)iv[i]=p-(p/i)*iv[p%i]%p;for(int i=0;i<p;i++)square[i*i%p]=1;W all=(W(1)<<(2*D))-1;for(int t=0;t<p;t++){int u=cube(t),d=m(1-u);if(!u||!d){bits[t]=all;continue;}int A=div(-I(17*u+129)*u*u-69*u-1,cube(d)),B=div(3LL*(u*u+10*u+7),m(d*d));int dis=m(I(9)*B*B-4LL*A*m(I(B)*B*B)-108-27LL*A*A+54LL*A*B);if(!dis){bits[t]=all;continue;}Pt o{0,p-1},g=chord(o,o,A,B),q=g;for(int n=1;n<=D;n++){Pt minus=chord(q,g,A,B);for(int sign=0;sign<2;sign++){Pt P=sign?minus:q;if(P.x==-1||square[m(I(u)*m(P.x*P.x)+div(u-1,3))])bits[t]|=W(1)<<(2*(n-1)+sign);}q=chord(o,minus,A,B);}}
 }};
int main(int ac,char**av){int H=ac>1?atoi(av[1]):1000,D=ac>2?atoi(av[2]):14;if(D>31)return 1;vector<Prime>ps;for(int p=1009;ps.size()<70;p++){bool ok=true;for(int q=2;q*q<=p;q++)if(p%q==0)ok=false;if(ok)ps.emplace_back(p,D);}W mask=(W(1)<<(2*D))-1;I count=0,cand=0;vector<I> hist(ps.size());int lo=1,hi=1;for(int b=1;b<=H;b++){while(4LL*lo*lo*lo<=1LL*b*b*b)lo++;while(1LL*hi*hi*hi<4LL*b*b*b)hi++;vector<int>ii;for(auto&p:ps)ii.push_back(p.iv[b%p.p]);for(int a=lo;a<hi&&a<=H;a++){if(gcd(a,b)>1||a==b)continue;count++;W survivors=mask;size_t j=0;for(;j<ps.size()&&survivors;j++){auto&p=ps[j];if(ii[j])survivors&=p.bits[(a%p.p)*ii[j]%p.p];hist[j]+=__builtin_popcountll(survivors);}while(survivors){int bit=__builtin_ctzll(survivors);survivors&=survivors-1;cout<<a<<' '<<b<<' '<<(bit&1?-(bit/2+1):(bit/2+1))<<'\n';cand++;}}}cerr<<"bound "<<H<<" terms "<<D<<" ratios "<<count<<" sections "<<count*2*D<<" survivors "<<cand<<'\n';for(size_t j=0;j<ps.size();j++)cerr<<ps[j].p<<":"<<hist[j]<<" ";cerr<<'\n';}
