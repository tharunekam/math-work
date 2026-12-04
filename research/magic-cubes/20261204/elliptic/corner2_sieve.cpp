#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
#include <gmpxx.h>
struct Pt{int x,y;};
int mod(long long x,int p){x%=p;return x<0?x+p:x;}
int powp(int a,int e,int p){int r=1;for(;e;e>>=1,a=(long long)a*a%p)if(e&1)r=(long long)r*a%p;return r;}
bool prime(int n){for(int j=2;j*j<=n;j++)if(n%j==0)return false;return n>1;}
struct Level{
 int p,sz;
 std::vector<unsigned short> left,right;
 std::vector<unsigned char> allowed;
 bool test(int i,int j)const{return allowed[left[i]*sz+right[j]];}
};
int reduce(const mpq_class& q,int p){
 int d=mpz_fdiv_ui(q.get_den_mpz_t(),p);
 return d?mod((long long)mpz_fdiv_ui(q.get_num_mpz_t(),p)*powp(d,p-2,p),p):-1;
}
bool build(Level& z,int p,int H,int H4,const std::array<mpq_class,4>& pars,const std::array<std::array<mpq_class,2>,4>& g, int tors){
 int DD=reduce(pars[0],p),delta=reduce(pars[1],p),x0=reduce(pars[2],p),y0=reduce(pars[3],p);
 if(DD<=0||delta<=0||x0<=0||y0<0||!mod(y0+4*DD,p)||!mod(y0-4*DD,p))return false;
 int dD=mod((long long)DD*delta,p),B=mod(16LL*dD*dD,p);std::array<Pt,4> gs;
 for(int i=0;i<4;++i){int x=reduce(g[i][0],p),y=reduce(g[i][1],p);if((x<0)!=(y<0))abort();if(x>=0&&mod((long long)y*y-(long long)x*x*x-B,p))abort();gs[i]={x,y};}
 std::vector<Pt> pts{{-1,-1}};std::vector<int> lookup(p*p,-1);
 for(int x=0;x<p;x++)for(int y=0;y<p;y++)if(!mod((long long)y*y-(long long)x*x*x-B,p)){lookup[x*p+y]=pts.size();pts.push_back({x,y});}
 int N=pts.size();z.p=p;z.sz=N;
 auto id=[&](Pt a){return a.x<0?0:lookup[a.x*p+a.y];};
 std::vector<int> inverse(p);for(int k=1;k<p;k++)inverse[k]=powp(k,p-2,p);
 auto plus=[&](int i,int j){
  if(!i)return j;if(!j)return i;
  auto a=pts[i],b=pts[j];if(a.x==b.x && !mod(a.y+b.y,p))return 0;
  int s=a.x==b.x?mod(3LL*a.x*a.x*inverse[mod(2*a.y,p)],p):mod((long long)(b.y-a.y)*inverse[mod(b.x-a.x,p)],p);
  int xx=mod(s*s-a.x-b.x,p),yy=mod(s*(a.x-xx)-a.y,p);int n=lookup[xx*p+yy];if(n<0)abort();return n;};
 std::vector<bool> ok(N),cube(p);ok[0]=true;for(int i=0;i<p;i++)cube[mod((long long)i*i*i,p)]=true;
 int base=mod((long long)delta*y0,p),X3=mod((long long)x0*x0*x0,p),iv1=inverse[mod(y0+4*DD,p)],iv2=inverse[mod(y0-4*DD,p)];
 for(int j=1;j<N;j++){int diff=mod(pts[j].y-base,p);if(!diff){ok[j]=true;continue;}int Z3=mod((long long)X3*inverse[diff],p);if(!cube[Z3])continue;int Y=mod(y0+(long long)delta*Z3,p);ok[j]=cube[mod((long long)(Y+4*DD)*iv1,p)]&&cube[mod((long long)(Y-4*DD)*iv2,p)];}
 int ns=tors? id({0,mod((tors==1?4:-4)*dD,p)}):0;
 std::array<std::vector<int>,4> mult;
 for(int i=0;i<4;i++){auto& a=mult[i];a.resize(2*H+1);int g=id(gs[i]);
  for(int j=1;j<=H;j++){a[H+j]=plus(a[H+j-1],g);auto t=pts[a[H+j]];a[H-j]=t.x<0?0:lookup[t.x*p+mod(-t.y,p)];}}
 for(int a=0;a<=2*H;a++)for(int b=0;b<=2*H;b++){z.left.push_back(plus(mult[0][a],mult[1][b]));if(b>=H-H4 && b<=H+H4)z.right.push_back(plus(ns,plus(mult[2][a],mult[3][b])));}
 z.allowed.resize(N*N);
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)z.allowed[i*N+j]=ok[plus(i,j)];
 return true;
}
int main(int argc,char** argv){
 int H=std::atoi(argv[1]),levels=std::atoi(argv[2]),tors=std::atoi(argv[3]),H4=H;std::ifstream in(argc>4?argv[4]:"corner2-model.txt");std::array<mpq_class,4> pars;for(auto&q:pars)in>>q;std::array<std::array<mpq_class,2>,4> gs;for(auto&row:gs)in>>row[0]>>row[1];if(!in)abort();
 std::vector<Level> sieve;for(int p=7;(int)sieve.size()<levels;++p)if(p%3==1&&prime(p)){
  Level z;if(build(z,p,H,H4,pars,gs,tors))sieve.push_back(std::move(z));}
 const int S=2*H+1,M=S*S,S4=2*H4+1,M4=S*S4;uint64_t pass=0,tests=(uint64_t)M*M4;
 std::vector<uint64_t> count(levels);
 for(int i=0;i<M;i++)for(int j=0;j<M4;j++){
  bool ok=true;for(int k=0;k<levels;k++){if(!sieve[k].test(i,j)){ok=false;break;}++count[k];}
  if(ok){pass++;std::cout<<tors<<" "<<i/S-H<<" "<<i%S-H<<" "<<j/S4-H<<" "<<j%S4-H4<<"\n";}
 }
 std::cerr<<"H "<<H<<" vectors "<<tests<<" surviving "<<pass<<" levels "<<levels<<" final_prime "<<sieve.back().p<<"\n";
 for(int i=0;i<levels;i++)std::cerr<<sieve[i].p<<":"<<count[i]<<" ";std::cerr<<"\n";
}
