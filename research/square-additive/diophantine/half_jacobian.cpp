// Cantor addition on y^2=f(x), with q-adic good reductions used to screen degree-one and split full-row divisors.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using Num=std::uint64_t;
using P=std::vector<int>;
using D=std::pair<P,P>;
using A=std::vector<mpq_class>;
struct Curve{
  int p; std::vector<int> inv,root; P f;std::vector<int> col;std::set<D> full;
  explicit Curve(int q):p(q),inv(q),root(q,-1){inv[1]=1;for(int i=2;i<p;++i)inv[i]=p-p/i*inv[p%i]%p;for(int i=0;i<p;++i)root[i*i%p]=i;}
  int mod(int z)const{z%=p;return z<0?z+p:z;}
  int rat(const mpq_class& z)const{int b=mpz_fdiv_ui(z.get_den_mpz_t(),p);return b?mpz_fdiv_ui(z.get_num_mpz_t(),p)*inv[b]%p:-1;}
  P clip(P a)const{while(!a.empty()&&!a.back())a.pop_back();return a;}
  P add(P a,const P& b,int k=1)const{a.resize(std::max(a.size(),b.size()));for(unsigned i=0;i<b.size();++i)a[i]=mod(a[i]+k*b[i]);return clip(a);}
  P mul(const P& a,const P& b)const{if(a.empty()||b.empty())return {};P c(a.size()+b.size()-1);for(unsigned i=0;i<a.size();++i)for(unsigned j=0;j<b.size();++j)c[i+j]=(c[i+j]+a[i]*b[j])%p;return clip(c);}
  P scale(P a,int k)const{for(int &w:a)w=mod(w*k);return clip(a);}
  std::pair<P,P> div(P a,const P& b)const{if(b.empty())std::abort();P q(a.size()>=b.size()?a.size()-b.size()+1:0);auto s=inv[b.back()];while(a.size()>=b.size()){auto k=a.size()-b.size();int v=a.back()*s%p;q[k]=v;for(unsigned i=0;i<b.size();++i)a[i+k]=mod(a[i+k]-v*b[i]);while(!a.empty()&&!a.back())a.pop_back();}return {q,a};}
  P exact(P a,const P& b)const{auto [q,r]=div(a,b);if(!r.empty())std::abort();return q;}
  std::array<P,3> xgcd(P a,P b)const{P s{1},t{},ss{},tt{1};while(!b.empty()){
      auto [q,r]=div(a,b);std::swap(a,b);b=r;auto z=add(s,mul(q,ss),-1);s=ss;ss=z;z=add(t,mul(q,tt),-1);t=tt;tt=z;
    }int v=inv[a.back()];return {scale(a,v),scale(s,v),scale(t,v)};}
  D neg(const D&a)const{return {a.first,scale(a.second,-1)};}
  D plus(const D&a,const D&b)const{
    if(a.first.size()==1)return b;if(b.first.size()==1)return a;
    const auto &[u,v]=a;const auto &[w,z]=b;auto [d1,l,r]=xgcd(u,w);auto [d,k,h]=xgcd(d1,add(v,z));
    P U=exact(mul(u,w),mul(d,d));P V=div(exact(add(mul(k,add(mul(mul(l,u),z),mul(mul(r,w),v))),mul(h,add(mul(v,z),f))),d),U).second;
    while(U.size()>3){P W=exact(add(f,mul(V,V),-1),U);U=scale(W,inv[W.back()]);V=scale(div(V,U).second,-1);}
    return {U,V};
  }
  P poly(const A& q)const{P v;for(auto &x:q){int z=rat(x);if(z<0)return {-1};v.push_back(z);}return clip(v);}
  D point(int x,int y)const{return {{mod(-x),1},y?P{y}:P{}};}
  bool init(const A&c,const std::vector<std::pair<A,A>>&gg,std::vector<D>&gs){
    f={1};for(auto &z:c){int a=rat(z);if(a<0||std::find(col.begin(),col.end(),a)!=col.end())return false;col.push_back(a);f=mul(f,{a,1});}
    for(auto &[u,v]:gg){auto a=poly(u),b=poly(v);if(a==P{-1}||b==P{-1})return false;gs.push_back({a,b});if(!div(add(f,mul(b,b),-1),a).second.empty())std::abort();}
    std::vector<D> pt={{{1},{}}};
    for(int x=0;x<p;++x){int fz=1;bool ok=true;for(int c0:col){int a=(x+c0)%p;if(root[a]<0){ok=false;break;}fz=fz*a%p;}
      if(ok){int y=root[fz];pt.push_back(point(x,y));if(y)pt.push_back(point(x,p-y));}}
    for(unsigned i=0;i<pt.size();++i)for(unsigned j=0;j<=i;++j)full.insert(plus(pt[i],pt[j]));return true;
  }
};
struct Trial{int parity,sign,shift;};
bool prime(int n){for(int i=2;i<=n/i;++i)if(n%i==0)return false;return true;}
int main(int argc,char**argv){
  if(argc!=3&&argc!=4)return 2;int np=std::stoi(argv[1]),radius=std::stoi(argv[2]);if(radius<0||radius>4)return 2;
  int id,nn,ns;
  while(std::cin>>id>>nn>>ns){
    A c(5);for(auto&x:c)std::cin>>x;
    std::vector<std::pair<A,A>> gg;for(int i=0;i<nn;++i){int n,m;std::cin>>n>>m;A u(n),v(m);for(auto &q:u)std::cin>>q;for(auto &q:v)std::cin>>q;gg.push_back({u,v});}
    // Four half-divisors first, then m nonbranch extras, four marked points, then five branch points.
    std::vector<int> mask(ns),tor(ns);std::vector<Trial> trials;int nbase=nn-9,b=2*radius+1,box=b*b*b*b;
    for(int i=0;i<ns;++i){std::cin>>mask[i]>>tor[i];if(!mask[i])std::abort();int other=mask[i]&(mask[i]-1);
      for(int sg=other;;sg=(sg-1)&other){for(int sh=0;sh<box;++sh)trials.push_back({i,sg,sh});if(!sg)break;}}
    auto initial=trials.size();
    for(int p=43,k=0;k<np&&!trials.empty();++p)if(prime(p)){
      Curve K(p);std::vector<D>gs;if(!K.init(c,gg,gs))continue;++k; if(argc==4&&std::stoi(argv[3]))K.full={D{P{1},P{}}};
      std::vector<D>shifts={{{1},{}}};
      for(int j=0;j<4;++j){std::vector<D>ss;D cur={{1},{}};for(int z=0;z<radius;++z)cur=K.plus(cur,K.neg(gs[nbase+j]));
        for(int t=-radius;t<=radius;++t){for(const D &pr:shifts)ss.push_back(K.plus(pr,cur));cur=K.plus(cur,gs[nbase+j]);}shifts.swap(ss);}
      std::map<std::pair<int,int>,D>memo;std::vector<Trial>surv;
      for(const auto &r:trials){
        auto key=std::make_pair(r.parity,r.sign);auto it=memo.find(key);
        if(it==memo.end()){D cur={{1},{}};for(int j=0;j<nbase;++j)if(mask[r.parity]>>j&1)cur=K.plus(cur,(r.sign>>j&1)?K.neg(gs[j]):gs[j]);
          for(int j=0;j<5;++j)if(tor[r.parity]>>j&1)cur=K.plus(cur,gs[nbase+4+j]);it=memo.emplace(key,cur).first;}
        if(K.full.count(K.plus(it->second,shifts[r.shift])))surv.push_back(r);
      }trials.swap(surv);
    }
    std::cout<<"summary "<<id<<' '<<initial<<' '<<trials.size()<<'\n';for(const auto &r:trials)std::cout<<"candidate "<<id<<' '<<r.parity<<' '<<r.sign<<' '<<r.shift<<'\n';
  }
 return 0;
}
