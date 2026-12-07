#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <utility>
using L=std::int64_t;
using Q=__int128;
static bool leq(Q a,Q b,Q c,Q d){
 if(a<0 && c>=0)return true;
 if(a>=0 && c<0)return false;
 if(a<0)return leq(-c,d,-a,b);
 Q u,v;
 if(!__builtin_mul_overflow(a,d,&u)&&!__builtin_mul_overflow(c,b,&v))return u<=v;
 // Continued fractions compare unsigned ratios without cross-products.
 bool reversed=false;
 while(true){
  if(a/b!=c/d)return reversed?a/b>c/d:a/b<c/d;
  Q r=a%b,s=c%d;if(!r||!s)return reversed?!s:!r;
  a=b;b=r;c=d;d=s;reversed=!reversed;
 }
}
template<typename Type> std::vector<Type> get(std::istream &in, std::size_t n) {
 std::vector<Type> v(n);in.read(reinterpret_cast<char*>(v.data()),n*sizeof(Type));
 if(!in)throw std::runtime_error("incomplete numeric input");return v;
}
int main(int argc, char**argv){
 if(argc!=2)return 1;std::ifstream in(argv[1],std::ios::binary);
 auto p=get<L>(in,5);L n=p[0],width=p[1],dims=p[2],T=p[3],D=p[4];
 auto S=get<L>(in,n),U=get<L>(in,n),diag=get<L>(in,n);
 auto Y=get<L>(in,width*n),Z=get<L>(in,width*n),F=get<L>(in,dims*n),WF=get<L>(in,dims*n);
 if(in.peek()!=std::istream::traits_type::eof())return 2;
 Q q=Q(D)*127*127*1000000;
 for(L i=0;i<n;i++)for(L j=0;j<=i;j++){
  Q M=Q(4)*T*S[i]*S[j]*U[i]*U[j], e=0;
  if(i==j)e=Q(diag[i])*U[i];
  else if(M<=(Q(1)<<65)-4){
   L val=0;for(L k=0;k<width;k++)val+=Y[i*width+k]*Z[j*width+k];e=val;
  }else{
   __int128 v=0;for(L k=0;k<width;k++)v+=__int128(Y[i*width+k])*Z[j*width+k];
   e=Q(v);
  }
  L field=0;for(L k=0;k<dims;k++)field+=F[i*dims+k]*WF[j*dims+k];
  if(leq(M-25*e,M,field+q/1000000,q))std::cout<<i<<' '<<j<<'\n';
 }
}
