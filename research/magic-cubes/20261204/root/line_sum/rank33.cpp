// For positive x<y<z, their short ratios multiply to the long ratio.
// Test an UNBOUNDED last sum-pair using its exact rational cube class.
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <fstream>
#include <set>
#include <tuple>
#include <string>
using namespace std;
using Z=mpz_class;using Q=mpq_class;
struct Red{int a,b;};struct Local{int p,di;vector<Red> r;vector<char> good;};
bool prime(int x){for(int i=2;i*i<=x;++i)if(x%i==0)return false;return true;}
Z gcdz(Z a,Z b){Z z;mpz_gcd(z.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return z;}
int main(int argc,char** argv){
 if(argc!=3)return 2;
 const Z D("13293998056584952174157235");Z target(argv[2]);
 if(target<=0)return 2;
 vector<Q> ratios;ifstream input(argv[1]);Z a,b,c,e;
 while(input>>a>>b>>c>>e){Q u(a,b),v(c,e);if(!(0<u&&u<v&&u*u*u+v*v*v==D))return 3;
 Q f=u/v;f.canonicalize();ratios.push_back(f);}
 if(ratios.size()!=9439||set<Q>(ratios.begin(),ratios.end()).size()!=ratios.size())return 4;
 vector<Local> ls;
 for(int p=7;ls.size()<48;p+=6)if(prime(p)&&mpz_fdiv_ui(target.get_mpz_t(),p)){
  int t=mpz_fdiv_ui(target.get_mpz_t(),p);Local h{p,t,{},vector<char>(p)};vector<char> cc(p);
  for(int x=0;x<p;x++)cc[(long long)t*x%p*x%p*x%p]=1;
  h.good=cc;
  for(const Q& r:ratios){
    int a0=mpz_fdiv_ui(r.get_num_mpz_t(),p),b0=mpz_fdiv_ui(r.get_den_mpz_t(),p);
    int aa=(long long)a0*a0%p*a0%p,bb=(long long)b0*b0%p*b0%p;
    if((!aa&&!bb)||(target==D&&!cc[(aa+bb)%p]))return 5;
    h.r.push_back({aa,bb});
  }
  ls.push_back(move(h));
 }
 size_t prod=0,quot=0,post=0,hits=0;vector<unsigned long long>stage(ls.size());
 for(int i=0;i<(int)ratios.size();i++)for(int j=i;j<(int)ratios.size();j++)for(int mode=0;mode<=int(i!=j);mode++){
  mode?quot++:prod++;
  bool ok=true;for(size_t k=0;k<ls.size();k++){
   const auto &g=ls[k];const auto u=g.r[i],v=g.r[j];
   int s=(u.a*(mode?v.b:v.a)+u.b*(mode?v.a:v.b))%g.p;
   // If both homogeneous products vanish before normalization, s=0:
   // pass conservatively, never discard the lifted projective point.
   if(!g.good[s]){ok=false;break;}stage[k]++;
  }
  if(!ok)continue;post++;
  Q r=ratios[i];if(mode)r/=ratios[j];else r*=ratios[j];if(r>1)r=1/r;
  Z n=r.get_num(),m=r.get_den(),S=n*n*n+m*m*m;Q q(S,target);q.canonicalize();Z rn,rd;
  int en=mpz_root(rn.get_mpz_t(),q.get_num_mpz_t(),3),ed=mpz_root(rd.get_mpz_t(),q.get_den_mpz_t(),3);
  if(en&&ed){hits++;cout<<"match "<<i<<' '<<j<<' '<<mode<<' '<<r<<' '<<rn<<'/'<<rd<<"\n";}
 }
 cout<<"products "<<prod<<" quotients "<<quot<<" post_sieve "<<post<<" exact_matches "<<hits<<"\n";
 for(size_t k=0;k<ls.size();++k)cout<<"stage "<<ls[k].p<<" "<<stage[k]<<"\n";
}
