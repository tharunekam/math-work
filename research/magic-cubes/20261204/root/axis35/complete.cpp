#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using U=uint64_t;using W=__uint128_t;using Six=std::array<U,6>;using F=std::vector<std::pair<U,int>>;
static W cube(U x){return W(x)*x*x;}
static U sqroot(W a){U r=U(sqrtl((long double)a));while(W(r)*r>a)--r;while(W(r+1)*(r+1)<=a)++r;return r;}
static U cbroot(W a){U r=U(cbrtl((long double)a));while(cube(r)>a)--r;while(cube(r+1)<=a)++r;return r;}
static std::vector<int> primes;
static F factor(U x){F f;for(U p:primes){if(p*p>x)break;if(x%p==0){int e=0;do{x/=p;++e;}while(x%p==0);f.emplace_back(p,e);}}if(x>1)f.emplace_back(x,1);return f;}
static F merge(F a,F b,int m=1){std::map<U,int> c(a.begin(),a.end());for(auto [p,e]:b)c[p]+=m*e;return F(c.begin(),c.end());}
static void divs(const F& f,size_t i,U h,U limit,std::vector<U>& out){if(i==f.size()){out.push_back(h);return;}auto [p,e]=f[i];for(int j=0;j<=e;++j){divs(f,i+1,h,limit,out);if(j==e||h>limit/p)break;h*=p;}}
struct Counts{U strips=0,denominators=0,divisors=0,positive_pairs=0,eight_distinct=0,known_cols=0,residue_pass=0,cube_hits=0,distinct_hits=0;};
int main(int argc,char**argv){if(argc!=4){std::cerr<<"usage: complete strips.tsv Q witnesses.tsv\n";return 2;}int Q=std::stoi(argv[2]);if(Q<1||Q>2048)return 2;
 const int P=120000;std::vector<bool> composite(P+1);for(int i=2;i<=P;++i)if(!composite[i]){primes.push_back(i);if(i<=P/i)for(int j=i*i;j<=P;j+=i)composite[j]=true;}
 std::vector<F> qfac(Q+1);for(int q=1;q<=Q;++q)qfac[q]=factor(q);
 constexpr std::array<int,12> mods{7,9,13,19,31,37,43,61,67,73,79,97};std::vector<std::vector<bool>> residues;for(int m:mods){residues.emplace_back(m,false);for(int x=0;x<m;++x)residues.back()[x*x*x%m]=true;}
 std::ifstream in(argv[1]);std::ofstream out(argv[3]);if(!in||!out)return 3;Six s;Counts c;std::vector<Counts> byq(Q+1);std::set<Six> seen;
 while(in>>s[0]>>s[1]>>s[2]>>s[3]>>s[4]>>s[5]){
  assert(seen.insert(s).second&&s[0]<s[2]&&s[2]<s[4]);std::set<U> u(s.begin(),s.end());assert(u.size()==6&&*u.begin()>0&&*u.rbegin()<=60000);U g=0;for(U x:s)g=std::gcd(g,x);assert(g==1);
  for(int k=0;k<3;++k){assert(s[2*k+1]>s[2*k]);}
  W gap=cube(s[1])-cube(s[0]);assert(gap==cube(s[3])-cube(s[2])&&gap==cube(s[5])-cube(s[4]));
  ++c.strips;U a=s[0],b=s[2],e=s[4];U D=U(cube(b)-cube(a)),E=U(cube(e)-cube(a));F df=merge(factor(b-a),factor(b*b+a*b+a*a));W product=1;for(auto [p,k]:df)for(int i=0;i<k;++i)product*=p;assert(product==D);
  for(int q=1;q<=Q;++q){auto& t=byq[q];++t.denominators;W d=W(D)*cube(q),ee=W(E)*cube(q);U lim=cbroot(d-1);auto f=merge(df,qfac[q],3);std::vector<U> hs;divs(f,0,1,lim,hs);t.divisors+=hs.size();for(U h:hs){assert(d%h==0&&cube(h)<d);W z=4*(d/h)-W(h)*h;if(z%3)continue;z/=3;U r=sqroot(z);if(W(r)*r!=z||r<=h||(r-h)%2)continue;U x=(r-h)/2,y=x+h;assert(cube(y)-cube(x)==d);++t.positive_pairs;
    // The reduced common denominator of x and y must divide q; no requirement that it equal q until z is known.
    if(x==U(q)*s[0]||x==U(q)*s[1]){++t.known_cols;continue;}
    W n=cube(x)+ee;bool ok=true;for(size_t k=0;k<mods.size();++k)if(!residues[k][U(n%mods[k])]){ok=false;break;}if(ok)++t.residue_pass;
    std::set<U> eight{x,y};for(U v:s)eight.insert(U(q)*v);if(eight.size()==8)++t.eight_distinct;
    // Always check the exact cube, even when the modular sieve rejects it.
    U zroot=cbroot(n);if(cube(zroot)!=n)continue;assert(ok); if(std::gcd(std::gcd(std::gcd(U(q),x),y),zroot)!=1)continue;++t.cube_hits;
    std::set<U> roots{x,y,zroot};for(U v:s)roots.insert(U(q)*v);if(roots.size()!=9)continue;++t.distinct_hits;
    for(U v:s){out<<v<<'\t';}
    out<<q<<'\t'<<x<<'\t'<<y<<'\t'<<zroot<<'\n';out.flush();
   }
  }
  if(c.strips%100==0)std::cerr<<"strips "<<c.strips<<"\n";
 }
 assert(in.eof());std::cout<<"{\"strips\":"<<c.strips<<",\"max_common_denominator\":"<<Q<<",\"per_denominator\":[";
 for(int q=1;q<=Q;++q){auto t=byq[q];if(q>1)std::cout<<',';std::cout<<"{\"q\":"<<q<<",\"divisors\":"<<t.divisors<<",\"positive_pairs\":"<<t.positive_pairs<<",\"old_columns\":"<<t.known_cols<<",\"eight_distinct\":"<<t.eight_distinct<<",\"residue_pass\":"<<t.residue_pass<<",\"reduced_cube_hits\":"<<t.cube_hits<<",\"distinct_hits\":"<<t.distinct_hits<<"}";c.denominators+=t.denominators;c.divisors+=t.divisors;c.positive_pairs+=t.positive_pairs;c.known_cols+=t.known_cols;c.eight_distinct+=t.eight_distinct;c.residue_pass+=t.residue_pass;c.cube_hits+=t.cube_hits;c.distinct_hits+=t.distinct_hits;}
 std::cout<<"],\"strip_denominator_pairs\":"<<c.denominators<<",\"divisors\":"<<c.divisors<<",\"positive_pairs\":"<<c.positive_pairs<<",\"old_columns\":"<<c.known_cols<<",\"eight_distinct\":"<<c.eight_distinct<<",\"residue_pass\":"<<c.residue_pass<<",\"reduced_cube_hits\":"<<c.cube_hits<<",\"distinct_hits\":"<<c.distinct_hits<<",\"complete\":true}\n";
}
