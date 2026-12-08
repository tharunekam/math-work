#include <gmpxx.h>
#include <cmath>
#include <ctime>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <algorithm>
using Z = mpz_class;
using std::vector;

struct Point { Z x,z; };
struct Curve {
  Z n,a24;
  Z rem(const Z& z) const { Z r; mpz_mod(r.get_mpz_t(),z.get_mpz_t(),n.get_mpz_t()); return r; }
  Point twice(const Point& p) const {
    Z u=rem((p.x+p.z)*(p.x+p.z));
    Z v=rem((p.x-p.z)*(p.x-p.z)), t=u-v;
    return {rem(u*v),rem(t*(v+rem(a24*t)))};
  }
  Point add(const Point& p,const Point& q,const Point& diff) const {
    Z u=rem((p.x-p.z)*(q.x+q.z)),v=rem((p.x+p.z)*(q.x-q.z));
    Z s=u+v, t=u-v;
    return {rem(diff.z*rem(s*s)),rem(diff.x*rem(t*t))};
  }
  Point multiply(const Point& p,unsigned long k) const {
    if (!k) return {1,0};
    Point a=p,b=twice(p);
    unsigned long top=1; while (top<=k/2) top*=2;
    for (top/=2;top;top/=2) {
      if (k&top) {a=add(a,b,p); b=twice(b);}
      else {b=add(a,b,p); a=twice(a);}
    }
    return a;
  }
};
Z gcd(const Z& a,const Z& b){Z g; mpz_gcd(g.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return g;}
Z inv(const Z& a,const Z& m){Z g;if(!mpz_invert(g.get_mpz_t(),a.get_mpz_t(),m.get_mpz_t()))std::abort();return g;}
Z pow2(unsigned long e){Z a(1);mpz_mul_2exp(a.get_mpz_t(),a.get_mpz_t(),e);return a;}
struct Verdict { Z setup=1,stage1=1,stage2=1; bool ran1=false,ran2=false; };

Verdict run(const Z& n,unsigned long sigma,unsigned long b1,unsigned long b2,const vector<bool>& prime){
  Verdict result;
  Z s=sigma,u=s*s-5,v=4*s,u3=u*u*u,den=16*u3*v;
  result.setup=gcd(den,n);if(result.setup!=1)return result;
  Z t=v-u;Curve c{n, (t*t*t*(3*u+v)*inv(den,n))%n};
  Point q{c.rem(u3),c.rem(v*v*v)};
  for(unsigned long p=2;p<=b1;++p)if(prime[p]){
    unsigned long pp=p;while(pp<=b1/p)pp*=p;
    q=c.multiply(q,pp);
  }
  result.ran1=true;result.stage1=gcd(q.z,n);if(result.stage1!=1)return result;
  // For odd j <= 209, store [j]Q; all primes above B1 > 210 have the form 420k ± j.
  constexpr unsigned long T=420;
  vector<Point> baby(T/2);
  Point q2=c.twice(q);
  baby[1]=q;
  baby[3]=c.add(q,q2,q);
  for(unsigned long j=5;j<T/2;j+=2)baby[j]=c.add(baby[j-2],q2,baby[j-4]);
  Point step=c.multiply(q,T),prev{1,0},cur=step;
  unsigned long last=(b2+T/2)/T;
  Z accum=1;
  for(unsigned long k=1;k<=last;++k){
    unsigned long center=T*k;
    for(unsigned long j=1;j<T/2;j+=2){
      unsigned long lo=center-j,hi=center+j;
      if(!((lo>b1&&lo<=b2&&prime[lo])||(hi>b1&&hi<=b2&&prime[hi])))continue;
      Z delta=cur.x*baby[j].z-cur.z*baby[j].x;
      accum=c.rem(accum*c.rem(delta));
    }
    if(k<last){
      Point next=k==1 ? c.twice(cur) : c.add(cur,step,prev);
      prev=std::move(cur);cur=std::move(next);
    }
  }
  result.ran2=true;result.stage2=gcd(n,accum);return result;
}
int main(int argc,char** argv){
  if (argc < 5) return 1;
  unsigned long b1=std::stoul(argv[1]),b2=std::stoul(argv[2]);
  if(b1<=210 || b1>=b2 || b2>10000000) return 2;
  vector<bool> prime(b2+1,true);prime[0]=prime[1]=false;
  for(unsigned long i=2;i<=b2/i;i++)if(prime[i])for(unsigned long j=i*i;j<=b2;j+=i)prime[j]=false;
  for(int a=4;a<argc;++a){
    unsigned long sigma=std::stoul(argv[a]);
    vector<unsigned long> ps={2657,3761};
    std::string mode=argv[3];
    if(mode=="test" || mode.rfind("n=",0)==0)ps={0};
    for(auto p:ps) for(auto sign:{-1,1}){
      Z n; unsigned d=1;
      if(p==0){n=mode=="test" ? Z(1009)*1000003 : Z(mode.substr(2));if(sign==1)continue;}
      else{Z wing=pow2(p)+sign*pow2((p+1)/2)+1;d=mpz_divisible_ui_p(wing.get_mpz_t(),5)?5:1;n=wing/d;}
      std::clock_t start=std::clock();
      auto v=run(n,sigma,b1,b2,prime);
      Z f=1;
      for(auto g:{v.setup,v.stage1,v.stage2})if(g>1&&g<n){if(n%g!=0)return 3;f=g;break;}
      std::cout<<p<<'\t'<<sign<<'\t'<<d<<'\t'<<sigma<<'\t'<<b1<<'\t'<<b2<<'\t'<<v.setup<<'\t';
      if(v.ran1)std::cout<<v.stage1;else std::cout<<"NA";
      std::cout<<'\t';if(v.ran2)std::cout<<v.stage2;else std::cout<<"NA";
      std::cout<<'\t'<<f<<'\t'<<double(std::clock()-start)/CLOCKS_PER_SEC<<std::endl;
    }
  }
}
