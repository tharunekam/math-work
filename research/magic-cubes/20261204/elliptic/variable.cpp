#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I=long long;
struct Pt{int x=-1,y=0;};
struct Mod{
 int p;vector<int> iv, iscube;
 Mod(int p):p(p),iv(p),iscube(p){iv[1]=1;for(int x=2;x<p;x++) iv[x]=p-I(p/x)*iv[p%x]%p;for(int x=0;x<p;x++)iscube[m(I(x)*x*x)]=1;}
 int m(I a)const {a%=p;return a<0?a+p:a;}
 int div(I a,int b)const {return m(a*iv[b]);}
 int cube(int x)const{return m(I(x)*x*x);}
 Pt pairpt(int a,int b,int delta)const {int d=m(b-a);return {div(12LL*delta,d),div(36LL*delta*m(a+b),d)};}
 Pt plus(Pt a,Pt b)const {if(a.x==-1)return b;if(b.x==-1)return a;int s;if(a.x==b.x){if(m(a.y+b.y)==0)return {};s=div(3LL*a.x*a.x,m(2*a.y));}else{s=div(a.y-b.y,m(a.x-b.x));}int x=m(I(s)*s-a.x-b.x);return{x,m(I(s)*(a.x-x)-a.y)};}
 Pt neg(Pt a)const{return {a.x,m(-a.y)};}
 vector<int> extensions(int a,int b,int c,int d,vector<pair<int,int>>const& coeff,int degree)const {
 int gap=m(cube(b)-cube(a));vector<int> values(coeff.size(),-1);if(gap==0)return values;
 Pt P=pairpt(a,b,gap),Q=pairpt(c,d,gap);vector<Pt> ms(2*degree+1),ns(2*degree+1);
 for(int i=1;i<=degree;i++){ms[degree+i]=plus(ms[degree+i-1],P);ms[degree-i]=neg(ms[degree+i]);ns[degree+i]=plus(ns[degree+i-1],Q);ns[degree-i]=neg(ns[degree+i]);}
 for(size_t i=0;i<coeff.size();i++){auto [n,m0]=coeff[i];Pt R=plus(ms[n+degree],ns[m0+degree]);if(R.x>0)values[i]=cube(div(R.y-36LL*gap,m(6*R.x)));}
 return values;
 }
};
struct seed{int r,s,u,v;};
vector<int> getrect(const Mod& f,seed z){int k=f.div(z.r,f.m(z.s)),h=f.div(z.u,f.m(z.v));if(!k||!h||z.s%f.p==0||z.v%f.p==0)return {};int k2=f.m(I(k)*k),k6=f.cube(k2),v=f.div(k6-1,f.m(3*h));int A=f.div(h+v,2),B=f.div(h-v,f.m(2*k));return {f.m(A-1),f.m(B-k2),f.m(A+1),f.m(B+k2)};}
int main(int ac,char** av){int R=ac>1?atoi(av[1]):9,H=ac>2?atoi(av[2]):30,D=ac>3?atoi(av[3]):4;vector<pair<int,int>> coeff;for(int a=-D;a<=D;a++)for(int b=-D;b<=D;b++)if(abs(a)+abs(b)>1&&abs(a)+abs(b)<=D)coeff.push_back({a,b});int C=coeff.size();vector<Mod> primes;for(int p=997;p<1700;p+=3){bool prime=true;for(int q=2;q*q<=p;q++)if(p%q==0)prime=false;if(prime)primes.emplace_back(p);}I seeds=0,candidates=0;vector<I> survived(primes.size());for(int s=1;s<=R;s++)for(int r=1;r<s;r++){if(gcd(r,s)>1)continue;I r3=I(r)*r*r,s3=I(s)*s*s;__int128 r6=(__int128)r3*r3,s6=(__int128)s3*s3;for(int v=1;v<=H;v++)for(int u=1;u<=H;u++){if(gcd(u,v)>1)continue;__int128 L=3*s6*u*u,V=(r6-s6)*v*v; if(L+V<=6*s6*u*v||L-V<=6*(__int128)r3*s3*u*v)continue;seeds++;seed z{r,s,u,v};vector<int> live;for(size_t j=0;j<primes.size();j++){auto &f=primes[j];auto base=getrect(f,z);if(base.empty()){if(j==0){live.resize(C*C);iota(live.begin(),live.end(),0);}continue;}int a=base[0],b=base[1],c=base[2],d=base[3];auto hExt=f.extensions(a,b,c,d,coeff,D),vExt=f.extensions(a,c,b,d,coeff,D);int ca=f.cube(a);if(j==0){for(int i=0;i<C;i++)for(int l=0;l<C;l++)if(hExt[i]<0||vExt[l]<0||f.iscube[f.m(hExt[i]+vExt[l]-ca)])live.push_back(i*C+l);}else{int pos=0;for(int id:live){int i=id/C,l=id%C;if(hExt[i]<0||vExt[l]<0||f.iscube[f.m(hExt[i]+vExt[l]-ca)])live[pos++]=id;}live.resize(pos);}survived[j]+=live.size();if(live.empty())break;}
 for(int id:live){auto [a,b]=coeff[id/C];auto [c,d]=coeff[id%C];cout<<r<<' '<<s<<' '<<u<<' '<<v<<' '<<a<<' '<<b<<' '<<c<<' '<<d<<'\n';candidates++;}}}
 cerr<<"primes "<<primes.size()<<" coefficients "<<C<<" seeds "<<seeds<<" cases "<<seeds*C*C<<" candidates "<<candidates<<"\n";for(int i=0;i<(int)primes.size();i++)cerr<<primes[i].p<<":"<<survived[i]<<" ";cerr<<'\n';return 0;}
