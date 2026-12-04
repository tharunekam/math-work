// Exact finite rank verifier. g++ -O3 -std=c++17 finite_rank.cpp -lgmpxx -lgmp -o finite_rank
#include <gmpxx.h>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using I=mpz_class;using P=std::vector<I>;
void require(bool b,const char* s){if(!b)throw std::runtime_error(s);}
void put(P &v,const P &w,long c,int offset){if(w.empty()||!c)return;v.resize(std::max(v.size(),w.size()+offset));for(size_t t=0;t<w.size();++t)mpz_addmul_ui(v[t+offset].get_mpz_t(),w[t].get_mpz_t(),c);}
void factor(P&v,long a,long b){if(v.empty())return;v.push_back(0);for(size_t j=v.size()-1;j>0;--j){v[j]*=a;mpz_submul_ui(v[j].get_mpz_t(),v[j-1].get_mpz_t(),b);}v[0]*=a;while(v.size()>1&&!sgn(v.back()))v.pop_back();}
void trim(P&v){while(v.size()>1&&v.back()==0)v.pop_back();}
void primitive(P&v){I g=0;for(const auto& x:v){mpz_gcd(g.get_mpz_t(),g.get_mpz_t(),x.get_mpz_t());if(g==1)break;}require(g!=0,"zero polynomial");if(g!=1)for(auto& x:v)mpz_divexact(x.get_mpz_t(),x.get_mpz_t(),g.get_mpz_t());}
P numerator(int k,int m,int n){
 std::vector<P> prev(k+1),row(k+1);prev[0]={1};I denom0=1;
 for(long i=1;i<=k;++i){long h=n-k+i;
  for(long j=0;j<=i;++j){P q;long A,B;
   if(j==i){put(q,row[j-1],m*n,1);put(q,prev[j-1],k*h,0);A=k*h;B=0;}
   else{put(q,prev[j],k*h,0);if(j){put(q,row[j-1],(i-j+1)*(m-j)*m*n,1);put(q,prev[j-1],k*(m-j)*h,0);}A=k*(m-j)*h;B=(i-j)*m*n;}
   if(j)prev[j-1].clear();
   for(long s=j;s<i;++s)factor(prev[s],A,B);
   for(long s=0;s<j;++s)factor(row[s],A,B);
   trim(q);row[j]=std::move(q);denom0*=A;
  }std::swap(prev,row);
 }P out=prev[k];require(out.size()==size_t(k*(k-1)/2+1)&&out[0]==denom0,"bad numerator");primitive(out);return out;
}
void schur(P v){while(v.size()>1){size_t d=v.size()-1;I a=v.front(),b=v.back();require(abs(a)>abs(b),"Schur pivot not strict");P w(d);for(size_t j=0;j<d;++j){w[j]=a*v[j];mpz_submul(w[j].get_mpz_t(),b.get_mpz_t(),v[d-j].get_mpz_t());}trim(w);primitive(w);v.swap(w);}require(v[0]!=0,"zero terminal constant");}
int main(int ac,char**av){try{
 if(ac==5 && std::string(av[1])=="--poly"){
  const int k=std::stoi(av[2]),m=std::stoi(av[3]),n=std::stoi(av[4]);
  require(k>=2&&k<=20&&k<=m&&m<=n&&n<=10*k*k,"invalid coefficient case");
  for(const auto& v:numerator(k,m,n))std::cout<<v<<" ";
  std::cout<<"\n";return 0;
 }
 require(ac==5,"usage: finite_rank k first_m last_m max_n");auto arg=[&](int i){return std::stoi(av[i]);};int k=arg(1),first=arg(2),last=arg(3),N=arg(4);require(2<=k&&k<=20&&k<=first&&first<=last&&last<=N&&N<=10*k*k,"invalid range");long count=0;for(int m=first;m<=last;++m){for(int n=m;n<=N;++n){auto p=numerator(k,m,n);try{schur(p);}catch(...){std::cerr<<"Failed "<<k<<" "<<m<<" "<<n<<"\n";throw;}++count;}}std::cout<<"rank "<<k<<" m "<<first<<".."<<last<<" max_n "<<N<<" strict_disk_cases "<<count<<"\n";}catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 1;}}
