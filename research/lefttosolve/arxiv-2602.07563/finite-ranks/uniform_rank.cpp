// Exact all-real-dimensions circle certificate. Shares only the integer pivot kernel.
#define main finite_rank_cli
#include "finite_rank.cpp"
#undef main
#include <stdint.h>
#include <numeric>

using Tensor=std::vector<I>;
I power(long a,unsigned b){I x;mpz_ui_pow_ui(x.get_mpz_t(),a,b);return x;}
P interpolate(P a){
 const int d=int(a.size())-1;P c(d+1),basis{1};I fact=1;
 for(int r=0;r<=d;++r){
  require(mpz_divisible_p(a[0].get_mpz_t(),fact.get_mpz_t()),"nonintegral Newton coefficient");
  I q=a[0]/fact;
  for(size_t j=0;j<basis.size();++j)mpz_addmul(c[j].get_mpz_t(),q.get_mpz_t(),basis[j].get_mpz_t());
  for(int j=0;j<d-r;++j)a[j]=a[j+1]-a[j];
  basis.push_back(0);for(int j=int(basis.size())-1;j>=1;--j)basis[j]=basis[j-1]-r*basis[j];basis[0]*=-r;fact*=r+1;
 }
 return c;
}
P V_at(int k,int m,int n){int d=k*(k-1)/2;P v=numerator(k,m,n);I c=power(k,d),den=power(m*n,k)*v[0];
 for(int i=1;i<=k;++i)for(int j=0;j<i;++j)c*=(m-j)*(n-k+i);
 for(auto& t:v){t*=c;require(mpz_divisible_p(t.get_mpz_t(),den.get_mpz_t()),"nonintegral normalized numerator");mpz_divexact(t.get_mpz_t(),t.get_mpz_t(),den.get_mpz_t());}return v;}
I choose(int n,int r){I v;mpz_bin_uiui(v.get_mpz_t(),n,r);return v;}
int main(int ac,char**av){try{
 require(ac==2,"usage: uniform_rank rank");int k=std::stoi(av[1]);require(k>=2&&k<=15,"rank range");
 int d=k*(k-1)/2,D=d+1,s=k*(k+3)/2; Tensor T(size_t(D)*D*D);
 auto at=[&](int a,int b,int j)->I& {return T[(size_t(a)*D+b)*D+j];};
 for(int a=0;a<D;++a)for(int b=0;b<D;++b){P v=V_at(k,k+a,k+b);for(int j=0;j<D;++j)at(a,b,j)=std::move(v[j]);}
 // Convert the integer value grid to monomial coefficients, one axis at a time.
 for(int axis=0;axis<2;++axis)for(int h=0;h<D;++h)for(int j=0;j<D;++j){
  P v(D);for(int i=0;i<D;++i)v[i]=axis?at(h,i,j):at(i,h,j);
  v=interpolate(v);for(int i=0;i<D;++i)(axis?at(h,i,j):at(i,h,j))=std::move(v[i]);}
 // Compare this polynomial to the literal denominator-cleared recurrence on a
 // complete determining grid. Every raw pivot/edge has degrees at most (2,1)
 // in (m,n); there are s nodes. Candidate times the restored factors has at
 // most degrees (d+k,d+2k). The latter equal or are below (2s,s).
 long grid=0;
 for(int x=0;x<=2*s;++x){std::vector<P> partial(D,P(D));
  for(int b=0;b<D;++b)for(int j=0;j<D;++j)for(int a=d;a>=0;--a)partial[b][j]=partial[b][j]*x+at(a,b,j);
  for(int y=0;y<=s;++y){P value=V_at(k,k+x,k+y);
   for(int j=0;j<D;++j){I v=0;for(int b=d;b>=0;--b)v=v*y+partial[b][j];require(v==value[j],"raw recurrence grid mismatch");}
   ++grid;
  }
 }
 std::cout<<"determining_integer_boards "<<grid<<" degree_m "<<2*s<<" degree_n "<<s<<" unit_coefficients_each "<<D<<"\n"<<std::flush;
 // A(t)=(1+t)^d V((t-1)/(t+1)). Exact binomial transform.
 std::vector<P> K(D,P(D));for(int h=0;h<D;++h)for(int j=0;j<D;++j)for(int l=std::max(0,h-d+j);l<=std::min(j,h);++l){I v=choose(j,l)*choose(d-j,h-l);K[h][j]+=((j-l)%2 ? -v:v);}
 I sumabs=0;for(int a=0;a<D;++a)for(int b=0;b<D;++b){P c(D);for(int h=0;h<D;++h)for(int j=0;j<D;++j)mpz_addmul(c[h].get_mpz_t(),K[h][j].get_mpz_t(),at(a,b,j).get_mpz_t());
  for(int h=0;h<D;++h){at(a,b,h)=std::move(c[h]);sumabs+=abs(at(a,b,h));}
  require(at(a,b,d)>0,"exceptional Cayley point not positive");
 }
 // Bounded signed Kronecker packing, unit radius: each digit is bounded by sumabs^2.
 I bound=2*sumabs*sumabs+1;size_t bits=64*((mpz_sizeinbase(bound.get_mpz_t(),2)+63)/64),w=2*d+1,slots=w*w,L=bits/64;
 P pack(D);for(int h=0;h<D;++h)for(int b=d;b>=0;--b){I row=0;for(int a=d;a>=0;--a){row<<=bits;row+=at(a,b,h);}pack[h]<<=bits*w;pack[h]+=row;}
 I bias=0,mid=I(1)<<(bits-1);for(size_t i=0;i<slots;++i)mpz_setbit(bias.get_mpz_t(),bits*i+bits-1);
 for(int j=0;j<d;++j){I p=pack[j]*pack[j];for(int l=std::max(0,2*j-d);l<j;++l){I term=2*pack[l]*pack[2*j-l];if((l+j)%2)p-=term;else p+=term;}
  I v=p+bias;require(v>=0&&mpz_sizeinbase(v.get_mpz_t(),2)<=slots*bits,"packed overflow");std::vector<uint64_t> words(slots*L);size_t used=0;mpz_export(words.data(),&used,-1,sizeof(uint64_t),0,0,v.get_mpz_t());
  I least,t;for(size_t h=0;h<slots;++h){mpz_import(t.get_mpz_t(),L,-1,sizeof(uint64_t),0,0,words.data()+h*L);t-=mid;if(h==0||t<least)least=t;}
  require(least>0,"nonpositive angular coefficient");std::cout<<"theta "<<j<<" minimum "<<least<<"\n"<<std::flush;
 }
 schur(numerator(k,k,k));std::cout<<"PASS rank "<<k<<", "<<d*slots<<" positive circle coefficients, "<<D*D<<" positive coefficients at u=1, square Schur strict, full real board domain\n";
 }catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 1;}}
