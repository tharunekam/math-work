#include <algorithm>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <sstream>
#include <vector>
using U=uint64_t;
using I=long long;
using Z=mpz_class;
int main(int argc,char**argv){
  int D=std::stoi(argv[1]),maxR=std::stoi(argv[2]);std::vector<int> primes;
  for(int p=3;p<=173;p+=2){bool yes=true;for(int v:primes){if(v*v>p)break;if(p%v==0){yes=false;break;}}if(yes)primes.push_back(p);}
  std::vector<std::vector<char>> qr;for(int p:primes){std::vector<char> ok(p);for(int j=0;j<p;j++)ok[j*j%p]=1;qr.push_back(ok);}
  I a,b,models=0,hits=0,survive=0;U visits=0; Z C;
  while(std::cin>>a>>b>>C){
    models++;
    std::vector<std::vector<std::vector<U>>> rows;
    for(size_t i=0;i<primes.size();i++){
      int p=primes[i],aa=a%p,bb=b%p,cc=mpz_fdiv_ui(C.get_mpz_t(),p);std::vector<std::vector<U>> ft(p,std::vector<U>(p));
      for(int t=0;t<p;t++){
        std::vector<char> ok(p);for(int r=0;r<p;r++){int e=t*((t+aa*r)%p)%p*((t+bb*r)%p)%p*((t+cc*r)%p)%p;ok[r]=qr[i][e];}
        U m=0;for(int j=0;j<64;j++)if(ok[j%p])m|=U(1)<<j;
        for(int j=0;j<p;j++){ft[t][j]=m;m=(m>>1)|(U(ok[(j+64)%p])<<63);}
      }
      rows.push_back(std::move(ft));
    }
    for(int t=1;t<=D;t++){
      const int lo=-(t/a);
      for(int r=lo;r<=maxR;r+=64){
        U m=~U(0);for(size_t i=0;i<primes.size()&&m;i++){
          int p=primes[i],s=r%p;if(s<0)s+=p;m&=rows[i][t%p][s];
        }
        while(m){
          int v=r+__builtin_ctzll(m);m&=m-1;
          if(v>maxR||!v||std::gcd(v,t)!=1)continue;survive++;
          Z u=v,z=t,A=long(a),B=long(b);
          Z prod=z*(z+A*u)*(z+B*u)*(z+C*u);
          if(prod<0||!mpz_perfect_square_p(prod.get_mpz_t()))continue;
          Z y;mpz_sqrt(y.get_mpz_t(),prod.get_mpz_t());hits++;
          std::cout<<a<<' '<<b<<' '<<C<<' '<<v<<' '<<t<<' '<<y<<'\n';
        }
      }
      visits+=maxR-lo+1;
    }
  }
  std::cerr<<"models "<<models<<" den "<<D<<" max_num "<<maxR<<" coordinates "<<visits<<" exact_survivors "<<survive<<" hits "<<hits<<'\n';
}
