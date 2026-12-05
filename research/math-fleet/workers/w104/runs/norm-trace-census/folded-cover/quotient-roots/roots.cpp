#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <stdexcept>
#include <string>
#include <vector>

using V32 = char __attribute__((vector_size(32)));
using W16 = unsigned short __attribute__((vector_size(32)));

using byte=unsigned char;
using P=std::vector<byte>;
static byte table[256][256],inv[256],lo[256][32],hi[256][32];
static unsigned degree,fieldMod;
static void trim(P& a){while(!a.empty()&&!a.back())a.pop_back();}
static void monic(P& a){if(a.empty()||a.back()==1)return;const byte* r=table[inv[a.back()]];for(auto& x:a)x=r[x];}
static void setup(unsigned b,unsigned f){
 degree=b;fieldMod=(1u<<b)|f;unsigned size=1u<<b;
 for(unsigned x=0;x<size;x++)for(unsigned y=0;y<size;y++){unsigned s=0,t=x,v=y;while(v){if(v&1)s^=t;t*=2;if(t>=size)t^=fieldMod;v>>=1;}table[x][y]=s;if(s==1)inv[x]=y;}
 for(unsigned c=1;c<size;c++)if(!inv[c])throw std::runtime_error("bad field modulus");
 for(unsigned c=0;c<size;c++)for(unsigned v=0;v<32;v++){lo[c][v]=table[c][v%16];hi[c][v]=table[c][(v%16)<<4];}

}
static inline void axpy(byte* a,const byte* b,size_t n,byte c){
 V32 l,h,mask{};std::memcpy(&l,lo[c],32);std::memcpy(&h,hi[c],32);mask+=15;
 size_t i=0;for(;i+32<=n;i+=32){V32 x,t;std::memcpy(&x,b+i,32);std::memcpy(&t,a+i,32);t^=__builtin_ia32_pshufb256(l,x&mask)^__builtin_ia32_pshufb256(h,(V32)((W16)x>>4)&mask);std::memcpy(a+i,&t,32);}
 for(;i<n;i++)a[i]^=table[c][b[i]];
}
static P gcd(P a,P b){trim(a);trim(b);while(!b.empty()){byte invlead=inv[b.back()];while(a.size()>=b.size()){size_t off=a.size()-b.size();byte c=table[a.back()][invlead];axpy(a.data()+off,b.data(),b.size()-1,c);a.pop_back();trim(a);}a.swap(b);}monic(a);return a;}
using Word=uint64_t;
using Pair=long long __attribute__((vector_size(16)));
static byte reduceWord[65536];
static void kar(Word* out,const Word* a,const Word* b,size_t n,Word* space){
 if(n<=8){std::fill(out,out+2*n,0);for(size_t i=0;i<n;i++){Pair x{(long long)a[i],0};for(size_t j=0;j<n;j++){Pair v=__builtin_ia32_pclmulqdq128(x,Pair{(long long)b[j],0},0);out[i+j]^=(Word)v[0];out[i+j+1]^=(Word)v[1];}}return;}
 const size_t h=n/2;Word* u=space;Word* v=u+h;Word* mid=v+h;Word* rest=mid+2*h;
 for(size_t i=0;i<h;i++){u[i]=a[i]^a[i+h];v[i]=b[i]^b[i+h];}
 kar(out,a,b,h,rest);kar(out+n,a+h,b+h,h,rest);kar(mid,u,v,h,rest);
 for(size_t i=0;i<n;i++)mid[i]^=out[i]^out[n+i];for(size_t i=0;i<n;i++)out[h+i]^=mid[i];
}
static P mul(const P& a,const P& b,size_t limit){
 if(a.empty()||b.empty())return {};
 size_t length=std::min(limit,a.size()+b.size()-1),na=std::min(length,a.size()),nb=std::min(length,b.size());P result(length);
 if(std::min(na,nb)<=24){for(size_t i=0;i<na;i++)if(a[i])axpy(result.data()+i,b.data(),std::min(nb,length-i),a[i]);return result;}
 size_t n=1;while(4*n<std::max(na,nb))n*=2;
 std::vector<Word> buf(8*n+32);Word* x=buf.data();Word* y=x+n;Word* z=y+n;Word* space=z+2*n;
 for(size_t i=0;i<na;i++)x[i/4]|=Word(a[i])<<(16*(i%4));for(size_t i=0;i<nb;i++)y[i/4]|=Word(b[i])<<(16*(i%4));kar(z,x,y,n,space);
 for(size_t i=0;i<length;i++)result[i]=reduceWord[(z[i/4]>>(16*(i%4)))&65535];
 return result;
}
static P sq(const P& a){if(a.empty())return {};P z(2*a.size()-1);for(size_t i=0;i<a.size();i++)z[2*i]=table[a[i]][a[i]];return z;}
static P invseries(const P& f,size_t n){P z{1};while(z.size()<n){size_t w=std::min(2*z.size(),n);P x(f.begin(),f.begin()+std::min(f.size(),w));z=mul(sq(z),x,w);z.resize(w);}return z;}
static P mod(const P& x,const P& f,const P& reciprocal){
 if(x.size()<f.size())return x;size_t n=f.size()-1,w=x.size()-n;
 P back(w);for(size_t i=0;i<w;i++)back[i]=x[x.size()-1-i];P h=mul(back,reciprocal,w);h.resize(w);std::reverse(h.begin(),h.end());
 P result=mul(h,f,n);result.resize(n);for(size_t i=0;i<n;i++)result[i]^=x[i];trim(result);return result;
}
static P hexread(const std::string& h){P a;for(size_t i=0;i<h.size();i+=2)a.push_back((byte)strtoul(h.substr(i,2).c_str(),nullptr,16));return a;}
int main(int argc,char** argv){
 if(argc!=5){std::fprintf(stderr,"usage: native pencil relative_degree A_start count\n");return 2;}
 std::ifstream in(argv[1]);unsigned k,b,f,C;in>>k>>b>>f>>C;if(b>8||b<1||!in)return 2;setup(b,f);for(unsigned i=0;i<65536;i++){unsigned x=i;for(int j=15;j>=(int)b;j--)if((x>>j)&1)x^=fieldMod<<(j-b);reduceWord[i]=x;}
 P coeff[3];std::string line;for(unsigned i=0;i<3;i++){in>>line;coeff[i]=hexread(line);}
 unsigned p=std::strtoul(argv[2],nullptr,0),first=std::strtoul(argv[3],nullptr,0),count=std::strtoul(argv[4],nullptr,0);
 for(unsigned A=first;A<std::min(256u,first+count);A++){if(!A)continue;P f0=coeff[0];f0.resize(std::max({f0.size(),coeff[1].size(),coeff[2].size()}));axpy(f0.data(),coeff[1].data(),coeff[1].size(),A);axpy(f0.data(),coeff[2].data(),coeff[2].size(),table[A][A]);trim(f0);monic(f0);
 const size_t n=f0.size()-1;P rev(f0.rbegin(),f0.rend()),rec=invseries(rev,n),s{0,1};
 for(unsigned i=0;i<p*b;i++)s=mod(sq(s),f0,rec);
 if(s.size()<2)s.resize(2);s[1]^=1;P h=gcd(f0,s);
 std::printf("%u %zu ",A,h.size()-1);for(auto c:h)std::printf("%02x",c);std::printf("\n");std::fflush(stdout);}
}
