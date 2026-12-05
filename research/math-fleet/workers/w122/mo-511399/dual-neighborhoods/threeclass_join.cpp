#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
#include <gmpxx.h>
using Z=mpz_class;using W=std::uint64_t;using U=unsigned long;
struct C{Z a;U d;W h;};
W mix(W k){k=(k^(k>>30))*0xbf58476d1ce4e5b9ULL;k=(k^(k>>27))*0x94d049bb133111ebULL;return k^(k>>31);}
W dc(U n){W m=0;for(U p=2;p<=n;++p)if(n%p==0){m^=mix(p);n/=p;}return m;}
int main(int argc,char**argv){
 if(argc!=2)return 2;std::ifstream input(argv[1]);std::vector<U> qs;U x;while(input>>x)qs.push_back(x);
 std::vector<U> ps={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};
 U rows=0,co=0,screen=0,exact=0,triples=0,strong=0,u,v,N;
 while(std::cin>>u>>v>>N){
  ++rows;co+=N;std::vector<C>cs(N);for(auto&r:cs){std::cin>>r.a>>r.d;r.h=0;for(U bit=0;bit<64;++bit)if((r.d>>bit)&1)r.h^=mix(bit+1);}
  std::vector<std::vector<W>>fp(qs.size(),std::vector<W>(N));
  for(U l=0;l<ps.size();++l){U p=ps[l],m=p*p;std::vector<U>nr(p,1),tab(m);
   for(U i=0;i<p;++i)nr[i*i%p]=0;
   for(U j=1;j<m;++j)tab[j]=(j%p)?2*nr[j%p]:1+2*nr[j/p];
   for(U i=0;i<N;++i){
    U rem=mpz_fdiv_ui(cs[i].a.get_mpz_t(),m);
    for(U q=0;q<qs.size();++q){
     U t=(1+rem*(qs[q]%m))%m,charval=tab[t];
     if(t==0){Z z=1+cs[i].a*qs[q];U parity=0;
      while(mpz_divisible_ui_p(z.get_mpz_t(),p)){mpz_divexact_ui(z.get_mpz_t(),z.get_mpz_t(),p);parity^=1;}
      charval=parity+2*nr[mpz_fdiv_ui(z.get_mpz_t(),p)];}
     fp[q][i]|=W(charval)<<(2*l);
    }
   }
  }
  std::map<std::array<U,3>,std::set<U>> found;
  for(U q=0;q<qs.size();++q){if(qs[q]==u||qs[q]==v)continue;
   std::unordered_map<W,std::vector<U>>bucket;bucket.reserve(2*N);
   for(U i=0;i<N;++i){fp[q][i]^=cs[i].h;bucket[fp[q][i]].push_back(i);}
   for(U i=0;i<N;++i)for(U j=i+1;j<N;++j){
    auto b=bucket.find(fp[q][i]^fp[q][j]);if(b==bucket.end())continue;
    for(U k:b->second)if(k>j){
     ++screen;if((cs[i].d^cs[j].d^cs[k].d)!=0)continue;
     Z z=(1+cs[i].a*qs[q])*(1+cs[j].a*qs[q])*(1+cs[k].a*qs[q]);
     if(mpz_perfect_square_p(z.get_mpz_t())){++exact;found[{i,j,k}].insert(qs[q]);}
    }
   }
  }
  for(auto&[idx,ys]:found){++triples;
   Z a=cs[idx[0]].a,b=cs[idx[1]].a,c=cs[idx[2]].a,g;mpz_gcd(g.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());mpz_gcd(g.get_mpz_t(),g.get_mpz_t(),c.get_mpz_t());
   a/=g;b/=g;c/=g;std::set<Z>xs={g*u,g*v};for(U y:ys)xs.insert(g*y);
   Z z=c-a-b,p=a*b;if(z>0&&z%p==0)xs.insert(z/p);
   for(auto&h:xs){Z f=(1+a*h)*(1+b*h)*(1+c*h);if(!mpz_perfect_square_p(f.get_mpz_t()))std::abort();}
   if(xs.size()>=4){++strong;std::cout<<a<<" "<<b<<" "<<c<<" |";for(auto&h:xs)std::cout<<" "<<h;std::cout<<"\n";}
  }
 }
 std::cerr<<"pairs "<<rows<<" coefficient-incidences "<<co<<" local-candidates "<<screen<<" exact "<<exact<<" three-mark cells "<<triples<<" four-mark cells "<<strong<<" heights "<<qs.size()<<"\n";
}
