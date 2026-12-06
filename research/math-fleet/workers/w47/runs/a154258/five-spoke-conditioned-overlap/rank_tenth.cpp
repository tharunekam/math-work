#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using U=unsigned long;
U J=10000000;
vector<unsigned> primes;
void init(U N){vector<bool>a(N+1,true);a[0]=a[1]=false;for(U i=2;i<=N;i++)if(a[i]){primes.push_back(i);if(i<=N/i)for(U j=i*i;j<=N;j+=i)a[j]=false;}}
U inv(U a,U p){long t=0,nt=1,r=p,nr=a;while(nr){long q=r/nr;long z=t-q*nt;t=nt;nt=z;z=r-q*nr;r=nr;nr=z;}assert(r==1);return t<0?t+p:t;}
vector<U> candidates(U h,U maxj){assert(U(primes.back())*primes.back()>=h*maxj+1);vector<bool>a(maxj+1,true);a[0]=false;for(U p:primes){if(p*p>h*maxj+1)break;if(h%p==0)continue;U j=(p-inv(h%p,p))%p;for(U i=j;i<=maxj;i+=p)a[i]=false;if((p-1)%h==0&&(p-1)/h<=maxj&&(p-1)/h>0)a[(p-1)/h]=true;}vector<U> out;for(U j=1;j<=maxj;j++)if(a[j]){U p=h*j+1;if(p%5==1||p%5==4)out.push_back(p);}return out;}
mpz_class luc(U n){mpz_class x;mpz_lucnum_ui(x.get_mpz_t(),n);return x;}
mpz_class primitive(const vector<int>&S,int m){mpz_class a=1,b=1;for(int mask=0;mask<(1<<S.size());mask++){U d=m;for(int j=0;j<(int)S.size();j++)if(mask>>j&1)d*=S[j];if((S.size()-__builtin_popcount((unsigned)mask))%2)b*=luc(d);else a*=luc(d);}assert(mpz_divisible_p(a.get_mpz_t(),b.get_mpz_t()));return a/b;}
mpz_class product(const vector<U>&c,size_t l,size_t r){if(l==r)return 1;if(r-l==1)return mpz_class(c[l]);size_t m=(l+r)/2;return product(c,l,m)*product(c,m,r);}
int bound(mpz_class N,U h){auto c=candidates(h,2*J);size_t cut=upper_bound(c.begin(),c.end(),h*J+1)-c.begin();mpz_class z=product(c,0,cut),g;mpz_gcd(g.get_mpz_t(),N.get_mpz_t(),z.get_mpz_t());int found=0;cout<<" [";for(size_t j=0;j<cut&&g>1;j++){U p=c[j];if(mpz_divisible_ui_p(g.get_mpz_t(),p)){++found;cout<<p<<",";g/=p;while(mpz_divisible_ui_p(N.get_mpz_t(),p))N/=p;}}assert(g==1);size_t lo=cut,hi=c.size();assert(product(c,cut,hi)>N);while(hi-lo>1){size_t m=(lo+hi)/2;if(product(c,cut,m)<=N)lo=m;else hi=m;}cout<<"] "<<cut<<" "<<lo-cut<<" "<<c[lo]<<" "<<mpz_sizeinbase(N.get_mpz_t(),2);return found+lo-cut;}
int main(int argc,char**argv){if(argc>1)J=stoul(argv[1]);init(4000000);const vector<int> V={13,19,23,29,31};for(int mask=0;mask<32;mask++){if(__builtin_popcount((unsigned)mask)!=3)continue;vector<int>S;U D=1;for(int i=0;i<5;i++)if(mask>>i&1){S.push_back(V[i]);D*=V[i];cout<<V[i]<<",";}mpz_class n=primitive(S,1),n6=primitive(S,3);assert(mpz_divisible_p(n6.get_mpz_t(),n.get_mpz_t()));int r1=bound(n,2*D),r2=bound(n6/n,6*D);cout<<" R "<<r1<<" "<<r2<<" "<<r1+r2<<endl;}}
