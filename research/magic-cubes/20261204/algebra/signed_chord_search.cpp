#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <gmpxx.h>

using I=__int128_t;
using ll=long long;
using B=mpz_class;
static B raw(I x){__uint128_t v=x<0?-x:x;B r;mpz_import(r.get_mpz_t(),1,1,sizeof(v),0,0,&v);return x<0?-r:r;}
struct Point{B lower,upper,den;int kind;};
static I cube(ll a){return (I)a*a*a;}
static mpz_class exactcube(mpz_class a){mpz_pow_ui(a.get_mpz_t(),a.get_mpz_t(),3);return a;}
void add(std::vector<Point>& out,B l,B u,B d,int kind){
 if(d==0)return;
 if(d<0){l=-l;u=-u;d=-d;}
 if(l!=0 && u!=0){out.push_back({l,u,d,kind});out.push_back({-u,-l,d,kind});}
}
std::vector<Point> extensions(ll a,ll c,ll b,ll d){
 std::vector<Point> out;
 out.push_back({raw(-c),raw(-a),B(1),2});out.push_back({raw(-d),raw(-b),B(1),2});
 for(auto [x,y]:{std::pair{a,c},std::pair{b,d}}){
  I X=cube(x),Y=cube(y);
  add(out,raw(y)*raw(2*X-Y),raw(x)*raw(2*Y-X),raw(X+Y),0);
 }
 for(bool inverse:{false,true}){
  ll x=inverse?-d:b,y=inverse?-b:d;
  ll dx=x-a,dy=y-c;
  I f=cube(dy)-cube(dx),n=3*((I)c*c*dy-(I)a*a*dx);
  add(out,raw(a)*raw(f)+raw(dx)*raw(n),raw(c)*raw(f)+raw(dy)*raw(n),raw(f),1);
 }
 out.erase(std::remove_if(out.begin(),out.end(),[&](const Point& v){for(ll k:{a,b,c,d}){B n=raw(k)*v.den;if(v.lower==n || v.upper==n)return true;}return false;}),out.end());
 return out;
}
struct Mod{
 int p;std::vector<int> cb;std::vector<bool> ok;
 Mod(int m):p(m),cb(m),ok(m){for(int i=0;i<m;++i){cb[i]=1ll*i*i*i%m;ok[cb[i]]=true;}}
 bool possible(ll a,const Point& x,const Point& y) const{
  int xx=mpz_fdiv_ui(x.lower.get_mpz_t(),p),yy=mpz_fdiv_ui(y.lower.get_mpz_t(),p),dx=mpz_fdiv_ui(x.den.get_mpz_t(),p),dy=mpz_fdiv_ui(y.den.get_mpz_t(),p);
  return ok[(p+cb[xx*dy%p]+cb[yy*dx%p]-cb[(a%p+p)%p*dx%p*dy%p])%p];
 }
};
mpq_class exactrat(B n,B d){mpq_class q(n,d);q.canonicalize();return q;}
void exact(ll a,ll b,ll c,ll d,const Point& v,const Point& h,int p,int q,int r){
 auto l=exactrat(v.lower,v.den),l2=exactrat(h.lower,h.den);
 mpq_class w=l*l*l+l2*l2*l2-exactcube(mpz_class((long)a));
 if(w==0)return;int sign=(w<0?-1:1);if(w<0)w=-w;
 mpz_class n=w.get_num(),e=w.get_den(),z,zd;
 if(!mpz_root(z.get_mpz_t(),n.get_mpz_t(),3) || !mpz_root(zd.get_mpz_t(),e.get_mpz_t(),3))return;
 std::vector<mpq_class> ar={mpq_class((long)a),mpq_class((long)b),l,mpq_class((long)c),mpq_class((long)d),exactrat(v.upper,v.den),l2,exactrat(h.upper,h.den),mpq_class(sign*z,zd)};
 auto copy=ar;std::sort(copy.begin(),copy.end());if(std::adjacent_find(copy.begin(),copy.end())!=copy.end())return;
 std::cout<<"FOUND "<<p<<" "<<q<<" "<<r<<" ";for(auto& k:ar)std::cout<<k<<" ";std::cout<<"\n";std::cout.flush();
}
int main(int argc,char**argv){
 int H=std::atoi(argv[1]);std::vector<Mod> ps;for(int p:{19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223})ps.emplace_back(p);
 uint64_t pars=0,seeds=0,ext[5]={},surv[5]={};
 auto start=std::chrono::steady_clock::now();
 for(int r=1;r<=H;r++)for(int p=-H;p<=H;p++)for(int q=1;q<=H;q++){
  if(std::gcd(r,std::gcd(p,q))>1)continue;++pars;
  ll k=1ll*p*p+3ll*q*q,rc=1ll*r*r*r;
  std::array<ll,4> z={r*(rc-(p-3ll*q)*k),r*((p+3ll*q)*k-rc),k*k-rc*(p+3ll*q),rc*(p-3ll*q)-k*k};
  if(std::any_of(z.begin(),z.end(),[](ll v){return !v;}))continue;
  ll g=std::gcd(std::gcd(z[0],z[1]),std::gcd(z[2],z[3]));for(auto& v:z)v/=g;
  for(auto ijk:{std::array<int,3>{1,2,3},std::array<int,3>{2,1,3},std::array<int,3>{3,1,2}}){
   ll a=z[0],b=-z[ijk[1]],c=-z[ijk[2]],d=z[ijk[0]];
   std::array<ll,4> ss={a,b,c,d};std::sort(ss.begin(),ss.end());if(std::adjacent_find(ss.begin(),ss.end())!=ss.end())continue;
   if(cube(a)+cube(d)!=cube(b)+cube(c))abort();++seeds;
  auto v=extensions(a,c,b,d),h=extensions(a,b,c,d);
  for(const auto& X:v)for(const auto& Y:h){
   int kind=X.kind+Y.kind;++ext[kind];
   bool ok=true;for(const auto& md:ps)if(!md.possible(a,X,Y)){ok=false;break;}
   if(!ok)continue;
   ++surv[kind];exact(a,b,c,d,X,Y,p,q,r);
  }
  }
 }
 std::cout<<"H "<<H<<" params "<<pars<<" seeds "<<seeds<<" positive_extensions T/T "<<ext[0]<<" T/C "<<ext[1]<<" C/C "<<ext[2]<<" more "<<ext[3]<<" "<<ext[4]<<" sieve_survivors "<<surv[0]<<" "<<surv[1]<<" "<<surv[2]<<" "<<surv[3]<<" "<<surv[4]<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
}
