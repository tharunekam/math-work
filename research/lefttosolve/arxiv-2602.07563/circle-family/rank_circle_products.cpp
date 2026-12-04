// Independent GMP backend for C_j=[t^(2j)] A(it)A(-it).
// Fixed-width centered digits; we only form products with first index <= second.
#include <gmpxx.h>
#include <iostream>
#include <algorithm>
#include <vector>
#include <cstdint>
using Z=mpz_class;
int main(){
 unsigned d,w;if(!(std::cin>>d>>w)||d==0||w%64)return 1;
 size_t n=2*d+1,slots=n*n,L=w/64;
 std::vector<Z>P(d+1);
 for(unsigned s=0;s<=d;++s)for(unsigned a=0;a<=d;++a)for(unsigned b=0;b<=d;++b){
  Z v;if(!(std::cin>>v))return 2;P[s]+=v<<(w*(a+n*b));
 }
 Z bias=0,mid=Z(1)<<(w-1);
 for(size_t i=0;i<slots;i++)mpz_setbit(bias.get_mpz_t(),w*i+w-1);
 for(unsigned j=0;j<d;j++){
  Z a=P[j]*P[j];
  for(unsigned s=(2*j>d?2*j-d:0);s<j;s++){
   Z term=2*P[s]*P[2*j-s];
   if((s+j)%2)a-=term;else a+=term;
  }
  Z x=a+bias;if(x<0||mpz_sizeinbase(x.get_mpz_t(),2)>slots*w)return 3;
  std::vector<uint64_t> buf(slots*L);size_t filled=0;
  mpz_export(buf.data(),&filled,-1,sizeof(uint64_t),0,0,x.get_mpz_t());
  Z min,digit;
  for(size_t i=0;i<slots;i++){
   mpz_import(digit.get_mpz_t(),L,-1,sizeof(uint64_t),0,0,buf.data()+i*L);
   digit-=mid;if(!i || digit<min)min=digit;
  }
  std::cout<<min<<"\n"<<std::flush;
 }
}
