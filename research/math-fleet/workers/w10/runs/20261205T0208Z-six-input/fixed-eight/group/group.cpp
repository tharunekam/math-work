// Exact mixed projective-affine addition on v^2=u^3+A*u^2+B*u+C^2.
// Input affine marks x are in the original coordinate u=C*x, v=C*y.
#include <gmpxx.h>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using Z=mpz_class;
struct Aff {Z u,v;};
struct Point {Z X,Y,Zd;}; // reduced u=X/Zd^2, v=Y/Zd^3; Zd=0 denotes infinity
struct Hit {Z y; std::vector<int> word; int torsion;};
static Z exact(const Z& a,const Z& b){assert(mpz_divisible_p(a.get_mpz_t(),b.get_mpz_t()));Z q;mpz_divexact(q.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return q;}
static Z gcdZ(const Z& a,const Z& b){Z g;mpz_gcd(g.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return g;}
static bool divides(const Z& d,const Z& n){return mpz_divisible_p(n.get_mpz_t(),d.get_mpz_t());}
struct Checker{
  Z t,c,C,A,B,constant; int bound; std::vector<Aff> G;std::vector<int> word;std::array<Z,3> root,K;
  std::map<Z,Hit> hits; unsigned long long words=0,charts=0,zero=0;
  Checker(const Z& T,int b,Z scale=1):t(T),c(2*t*t-1),C(8*c*scale*scale),A((8+9*c)*scale*scale),B(C*(9+c)*scale*scale),constant(C*C*scale*scale),bound(b),root{-8*scale*scale,-c*scale*scale,-8*c*scale*scale}{
    for(int i=0;i<3;i++) K[i]=(root[i]-root[(i+1)%3])*(root[i]-root[(i+2)%3]);
  }
  Z rad(const Z& x)const{return (1+x)*(1+8*x)*(1+c*x);}
  void add_affine(const Z& x,const Z& y){assert(y*y==x*x*x+A*x*x+B*x+constant);G.push_back({x,y});}
  void append(const Z& x){Z f=rad(x),v;mpz_sqrt(v.get_mpz_t(),f.get_mpz_t());assert(v*v==f);add_affine(C*x,C*v);}
  Point plus(const Point& p,const Aff& q)const{
    if(p.Zd==0)return {q.u,q.v,1};
    const Z zz=p.Zd*p.Zd;
    Z d=q.u*zz-p.X, n=q.v*zz*p.Zd-p.Y;
    if(d==0){
      if(n!=0 || q.v==0)return {0,1,0};
      n=3*q.u*q.u+2*A*q.u+B; d=2*q.v;
    }
    const Z g=gcdZ(n,d);n=exact(n,g);d=exact(d,g);if(d<0){n=-n;d=-d;}
    const Z dd=d*d;
    Z X=exact(n*n-(p.X+(A+q.u)*zz)*dd,zz);
    Z Y=exact(n*(q.u*dd-X),p.Zd)-q.v*dd*d;
    return {X,Y,d};
  }
  void record(const Z& num,const Z& den,int shift){
    ++charts;if(den==0||num<=0||!divides(den,num))return;
    Z x=exact(num,den);if(hits.count(x))return;
    Z f=rad(x),y;mpz_sqrt(y.get_mpz_t(),f.get_mpz_t());assert(y*y==f);
    hits[x]={y,word,shift};
  }
  void visit(const Point& p){
    ++words;if(p.Zd==0){++zero;return;}const Z zz=p.Zd*p.Zd;
    record(p.X,C*zz,-1);
    for(int i=0;i<3;i++){Z h=p.X-root[i]*zz;if(h==0)continue;Z n=root[i]*h+K[i]*zz,d=C*h;
      if(d<0){d=-d;n=-n;}record(n,d,i);}
  }
  void dfs(const Point& p,unsigned pos,int budget,bool used){
    if(pos==G.size() || budget==0){visit(p);return;}
    dfs(p,pos+1,budget,used);
    for(int sign: {1,-1}){
      if(!used && sign<0)continue;
      Aff q={G[pos].u,sign*G[pos].v};Point cur=p;
      for(int j=1;j<=budget;j++){
        cur=plus(cur,q);word[pos]=sign*j;dfs(cur,pos+1,budget-j,true);
      }word[pos]=0;
    }
  }
  void run(){word.assign(G.size(),0);dfs({0,1,0},0,bound,false);}
};
int main(int argc,char**argv){
  if(argc!=2 && argc!=3)return 2;int bound=std::atoi(argv[1]);Z t,x;unsigned count;
  while(std::cin>>t){
    Z scale=1;if(argc==3)std::cin>>scale;std::cin>>count;Checker C(t,bound,scale);
    for(unsigned i=0;i<count;i++){std::cin>>x;if(argc==2)C.append(x);else{Z y;std::cin>>y;C.add_affine(x,y);}}C.run();
    std::cout<<"{\"t\":\""<<t<<"\",\"bound\":"<<bound<<",\"generators\":"<<count<<",\"words\":"<<C.words<<",\"infinity_words\":"<<C.zero<<",\"coordinate_tests\":"<<C.charts<<",\"hits\":[";bool first=true;
    for(auto const& [a,v]:C.hits){if(!first)std::cout<<",";first=false;std::cout<<"{\"x\":\""<<a<<"\",\"y\":\""<<v.y<<"\",\"torsion_index\":"<<v.torsion<<",\"word\":[";
      for(unsigned i=0;i<v.word.size();i++){if(i)std::cout<<",";std::cout<<v.word[i];}std::cout<<"]}";}std::cout<<"]}"<<std::endl;
  }
}
