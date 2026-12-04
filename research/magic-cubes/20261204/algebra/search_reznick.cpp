#include <array>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <gmpxx.h>
using I=__int128_t;
using U=__uint128_t;
struct XY{int i,j;};
static auto primitive(int h){
 std::vector<XY> ps;
 for(int j=1;j<=h;++j)for(int i=-h;i<=h;++i)if(std::gcd(i,j)==1)ps.push_back({i,j});
 return ps;
}
static mpz_class to_mp(I v){
 U w=(v<0?-v:v);
 mpz_class n;
 mpz_import(n.get_mpz_t(),1,1,sizeof(w),0,0,&w);
 return v<0?-n:n;
}
static mpz_class cube(I v){
 mpz_class z=to_mp(v);
 mpz_pow_ui(z.get_mpz_t(),z.get_mpz_t(),3);
 return z;
}
struct Sieve{
 int p;
 std::vector<int> cubes;
 std::vector<bool> ok;
 Sieve(int q):p(q),cubes(q),ok(q){
  for(int k=0;k<q;k++){cubes[k]=(long long)k*k*k%q;ok[cubes[k]]=true;}
 }
 int vc(I x) const {int r=(int)(x%p);return cubes[r>=0?r:r+p];}
 bool accepts(I f,I a,I b) const {return ok[(2*p+vc(f)-vc(a)-vc(b))%p];}
};
int main(int argc,char**argv){
 const int hl=std::atoi(argv[1]), ht=std::atoi(argv[2]);
 const auto ls=primitive(hl), ts=primitive(ht);
 std::vector<Sieve> sv;
 for(int p:{19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181})sv.emplace_back(p);
 uint64_t n=0,eight=0,positive=0,survive=0;
 auto start=std::chrono::steady_clock::now();
 for(auto [l,m]:ls){
  if(!l || std::abs(l)==m)continue;
  I k=(I)l*l*l, n3=(I)m*m*m, D=n3*n3-k*k, c=D*m;
  std::array<I,8> A,B,C;
  A={c*(n3-2*k),D*l*(2*n3-k),c*(n3+k),D*l*(-n3-k),c*(n3+k),D*l*(-n3-k),-m*(2*(2*k*n3*n3+k*k*k)+(n3*n3*n3+5*k*k*n3)),l*(2*(n3*n3*n3+2*k*k*n3)+(5*k*n3*n3+k*k*k))};
  B={0,0,6*c*k,-6*D*l*n3,-6*c*k,6*D*l*n3,0,0};
  C={c*(n3+2*k),-D*l*(2*n3+k),c*(n3-k),D*l*(n3-k),c*(n3-k),D*l*(n3-k),-m*(-2*(2*k*n3*n3+k*k*k)+(n3*n3*n3+5*k*k*n3)),l*(-2*(n3*n3*n3+2*k*k*n3)+(5*k*n3*n3+k*k*k))};
  for(auto [y,x]:ts){
   n++;
   I a=x*x,b=x*y,d=3*y*y;
   auto val=[&](int i){return A[i]*a+B[i]*b+C[i]*d;};
   I f3=val(2),f4=val(3),f5=val(4),f6=val(5);
   int sign=f3>0?1:-1;
   if(f3*sign<=0 || f6*sign<=0 || f4*sign>=0 || f5*sign>=0)continue;
   I f[8]={val(0),val(1),f3,f4,f5,f6,val(6),val(7)};
   for(int i:{0,1})for(int j:{6,7}){
    std::array<I,8> v={-f4,-f5,-f[i],f3,f6,f[1-i],-f[j],f[13-j]};
    if(std::any_of(v.begin(),v.end(),[&](I z){return z*sign<=0;}))continue;
    std::sort(v.begin(),v.end());if(std::adjacent_find(v.begin(),v.end())!=v.end())continue;
    ++eight;
    bool passes=true;for(const auto& s:sv)if(!s.accepts(f4,f[i],f[j])){passes=false;break;}
    if(!passes)continue;
    mpz_class r=cube(f4)-cube(f[i])-cube(f[j]);
    if(sgn(r)!=sign)continue;
    ++survive;
    mpz_class z; r=abs(r);
    if(mpz_root(z.get_mpz_t(),r.get_mpz_t(),3)){
      std::cout<<"HIT "<<l<<" "<<m<<" "<<y<<" "<<x<<" "<<i<<" "<<j<<" "<<z<<"\n";std::cout.flush();
    }
   }
  }
 }
 std::cout<<"H_lambda "<<hl<<" H_t "<<ht<<" pairs "<<n<<" positive_distinct_eight "<<eight<<" after_sieve_positive "<<survive<<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
}
