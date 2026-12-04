#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <cmath>
using namespace std;using I=long long; using W=uint64_t;
struct Pt{int x,y;};
struct Prime{int p,D;vector<int> iv,square,iscube;vector<W> bits;int blocks; int b2;
 int m(I z){z%=p;return z<0?z+p:z;}
 int cube(I z){return m(m(z*z)*z);}int div(I a,int b){return m(a*iv[b]);}
 Pt chord(Pt P,Pt Q,int A,int B){int s;if(P.x<0||Q.x<0)return {-1,-1};if(P.x==Q.x){if(P.y!=Q.y||P.y==0)return {-1,-1};s=div(3LL*A*m(P.x*P.x)+2LL*b2*P.x+B,m(3LL*P.y*P.y));}else{s=div(Q.y-P.y,m(Q.x-P.x));}int in=m(P.y-I(s)*P.x),l=m(cube(s)-A);if(!l)return {-1,-1};int x=m(div(b2-3LL*m(s*s)*in,l)-P.x-Q.x);return{x,m(I(s)*x+in)};}

 Prime(int p,vector<pair<int,int>>const& coeff,int D):p(p),D(D),iv(p),square(p),iscube(p),bits(p*((coeff.size()+63)/64)),blocks((coeff.size()+63)/64){iv[1]=1;for(int i=2;i<p;i++)iv[i]=p-(p/i)*iv[p%i]%p;for(int i=0;i<p;i++){square[i*i%p]=1;iscube[cube(i)]=1;}for(int s=0;s<p;s++){int z=m(-s),z2=m(z*z),z3=cube(z);int A=m(-17*z3+3*z2-3*z+1), B=m(-69*z3+9*z2+9*z+3), C=m(-z3-3*z2+21*z-1);b2=m(-129*z3-9*z2-27*z-3);int discr=m(I(m(b2*b2))*m(B*B)-4LL*A*cube(B)-4LL*C*cube(b2)-27LL*m(A*A)*m(C*C)+18LL*m(A*b2)*m(B*C));if(!discr||!A){for(int i=0;i<blocks;i++)bits[s*blocks+i]=~W(0);continue;}Pt o{1,m(-6*z)},g=chord(o,o,A,B);vector<Pt> xs(2*D+1),ys(2*D+1);for(int dir=0;dir<2;dir++){Pt q=dir?Pt{div(-1,2),div(3*z-3,2)}:g;vector<Pt>&ms=dir?ys:xs;ms[D]=o;ms[D+1]=q;for(int j=1;j<=D;j++){if(j>1)ms[D+j]=chord(o,chord(q,ms[D+j-1],A,B),A,B);ms[D-j]=chord(ms[D+j],g,A,B);}}
 for(size_t j=0;j<coeff.size();j++){auto [n,m0]=coeff[j];Pt q=(!n)?ys[D+m0]:(!m0)?xs[D+n]:chord(o,chord(xs[D+n],ys[D+m0],A,B),A,B);if(q.x<0||(iscube[q.x]&&square[div(I(q.x)*(3*z2+1)-1,3)]))bits[s*blocks+j/64]|=W(1)<<(j%64);}}}
};
int main(int ac,char**av){int H=ac>1?atoi(av[1]):1000,D=ac>2?atoi(av[2]):6;vector<pair<int,int>>coeff;for(int n=-D;n<=D;n++)for(int m=-D;m<=D;m++)if(abs(n)+abs(m)<=D&&(n||m)&&!(n==1&&m==-1)&&!(m==1&&!n))coeff.push_back({n,m});int blocks=(coeff.size()+63)/64;vector<Prime>ps;for(int p=1009;ps.size()<70;p++){bool ok=true;for(int q=2;q*q<=p;q++)if(p%q==0)ok=false;if(ok&&p%3==1)ps.emplace_back(p,coeff,D);}I count=0,cand=0;vector<I>hist(ps.size());int lo=1;vector<W>live(blocks);for(int b=1;b<=H;b++){vector<int>ii;for(auto&p:ps)ii.push_back(p.iv[b%p.p]);for(int a=lo;a<b;a++){if(gcd(a,b)>1||a==b)continue;count++;fill(live.begin(),live.end(),~W(0));if(coeff.size()%64)live.back()=(W(1)<<(coeff.size()%64))-1;for(size_t j=0;j<ps.size();j++){auto&p=ps[j];if(!ii[j])continue;int pos=(a%p.p)*ii[j]%p.p*blocks;int left=0;for(int i=0;i<blocks;i++){live[i]&=p.bits[pos+i];left+=__builtin_popcountll(live[i]);}hist[j]+=left;if(!left)break;}for(int i=0;i<blocks;i++){W bits=live[i];while(bits){int v=__builtin_ctzll(bits)+64*i;bits&=bits-1;auto [n,m]=coeff[v];cout<<a<<' '<<b<<' '<<n<<' '<<m<<'\n';cand++;}}}}cerr<<"bound "<<H<<" order "<<D<<" coeff "<<coeff.size()<<" ratios "<<count<<" sections "<<count*coeff.size()<<" survivors "<<cand<<'\n';for(size_t j=0;j<ps.size();j++)cerr<<ps[j].p<<":"<<hist[j]<<" ";cerr<<'\n';}
