#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
#include <stdexcept>
#include <wmmintrin.h>
#include <fstream>
#include <string>

using U=uint64_t;
using Wide=unsigned __int128;
using Poly=std::vector<U>;
static unsigned m;
static U modulus,reciprocal,card,coefficient_map[256];
static inline Wide carryless(U x,U y){
    __m128i z=_mm_clmulepi64_si128(_mm_set_epi64x(0,x),_mm_set_epi64x(0,y),0);
    Wide result; std::memcpy(&result,&z,sizeof(result)); return result;
}
static inline U mul(U x,U y){
    Wide z=carryless(x,y);
    U quotient=U(carryless(U(z>>m),reciprocal)>>m);
    return U(z^carryless(quotient,modulus));
}
static U power(U a,U e){U b=1;while(e){if(e&1)b=mul(b,a);a=mul(a,a);e>>=1;}return b;}
static U inverse(U a){if(!a)throw std::runtime_error("zero inverse");return power(a,card-2);}
static void trim(Poly& a){while(!a.empty()&&!a.back())a.pop_back();}
static void monic(Poly& a){if(a.empty()||a.back()==1)return;U v=inverse(a.back());for(U& x:a)x=mul(x,v);}
static void add(Poly& a,const Poly& b){if(a.size()<b.size())a.resize(b.size());for(size_t i=0;i<b.size();i++)a[i]^=b[i];trim(a);}
static Poly divide(Poly& a,const Poly& b){
    if(b.empty()||b.back()!=1)throw std::runtime_error("nonmonic divisor");
    Poly quotient(a.size()>=b.size()?a.size()-b.size()+1:0);
    while(a.size()>=b.size()){size_t k=a.size()-b.size();U c=a.back();quotient[k]=c;
        for(size_t i=0;i+1<b.size();i++)if(b[i])a[i+k]^=mul(c,b[i]);
        a.pop_back();trim(a);
    }
    return quotient;
}
static Poly gcd(Poly a,Poly b){while(!b.empty()){monic(b);divide(a,b);a.swap(b);}monic(a);return a;}
static Poly square(const Poly& a,const Poly& base){if(a.empty())return {};Poly b(2*a.size()-1);
    for(size_t i=0;i<a.size();i++)b[2*i]=mul(a[i],a[i]);divide(b,base);return b;
}
static void split(Poly f,std::vector<U>& roots){
    if(f.size()==1)return;
    if(f.size()==2){roots.push_back(f[0]);return;}
    for(unsigned k=0;k<m;k++){Poly a{0,U(1)<<k},tr=a;for(unsigned i=1;i<m;i++){a=square(a,f);add(tr,a);}
        Poly g=gcd(f,tr);if(g.size()<=1||g.size()==f.size())continue;
        Poly h=divide(f,g);if(!f.empty())throw std::runtime_error("inexact factor");
        split(g,roots);split(h,roots);return;}
    throw std::runtime_error("trace failed to separate two roots");
}
static U decode(char c){unsigned v=(c>='0'&&c<='9')?c-'0':c-'a'+10;return coefficient_map[v];}
static U evaluate(const char* c,U t){U r=0;for(size_t i=strlen(c);i--;)r=mul(r,t)^decode(c[i]);return r;}
int main(int argc,char** argv){
    if(argc<5||argc>6){std::fprintf(stderr,"usage: search pencil binary_degree irreducible_low A_start [count]\\n");return 2;}
    std::ifstream input(argv[1]);unsigned k,a,low,coefficient;input>>k>>a>>low>>coefficient;
    std::string polynomials[7];const char* coeff[7];for(unsigned i=0;i<7;i++){input>>polynomials[i];coeff[i]=polynomials[i].c_str();}
    if(!input||a>8)return 2;
    m=std::strtoul(argv[2],nullptr,0);if(m<2||m>62||m%a)return 2;
    card=U(1)<<m;modulus=card|std::strtoull(argv[3],nullptr,0);
    Wide rem=Wide(1)<<(2*m);reciprocal=0;for(int k=m;k>=0;k--)if((rem>>(k+m))&1){rem^=Wide(modulus)<<k;reciprocal|=U(1)<<k;}
    U beta=1,sub=U(1)<<a;
    if(a>1){bool found=false;for(U x=2;x<card&&!found;x++){U r=power(x,(card-1)/(sub-1)),z=r;for(U i=1;i<sub;i++){
        U val=0;for(int n=a;n>=0;n--)val=mul(val,z)^(((sub|low)>>n)&1);if(!val){beta=z;found=true;break;}z=mul(z,r);
    }}if(!found)throw std::runtime_error("base field embedding");}
    for(U i=0;i<sub;i++){U val=0;for(int n=a-1;n>=0;n--)val=mul(val,beta)^((i>>n)&1);coefficient_map[i]=val;}
    U C=coefficient_map[coefficient],A0=std::strtoull(argv[4],nullptr,0),end=argc==6?std::min<U>(card,A0+std::strtoull(argv[5],nullptr,0)):card;
    for(U A=A0;A<end;A++){U weights[]={1,A,mul(A,A)};Poly f;
        for(unsigned b=0;b<3;b++){size_t len=strlen(coeff[b]);if(f.size()<len)f.resize(len);
            for(size_t i=0;i<len;i++)f[i]^=mul(decode(coeff[b][i]),weights[b]);}
        trim(f);monic(f);Poly z{0,1};for(unsigned i=0;i<m;i++)z=square(z,f);add(z,{0,1});
        Poly linear=gcd(f,z);if(linear.size()<7)continue;
        std::vector<U> roots;split(linear,roots);
        std::vector<std::pair<U,U>> pairs;U D=U(1)<<k;
        for(U t:roots){if(t<2||(t&1))continue;
            U p=mul(A,evaluate(coeff[3],t))^evaluate(coeff[5],t),q=mul(A,evaluate(coeff[4],t))^evaluate(coeff[6],t);
            if(!q)continue;U X=mul(p,inverse(q)),lam=t^power(t,D),s=t^mul(t,t),V=mul(1^lam,X);
            if(!V||((mul(X,X)^mul(lam,X))!=C))continue;
            U J=1^mul(s,inverse(V)),k=mul(power(s,D),X);
            if(mul(mul(k,k),power(J,D+1))!=A)throw std::runtime_error("incorrect specialization");
            pairs.push_back({X,t});}
        if(pairs.size()<3)continue;
        std::printf("{\"k\":%u,\"m\":%u,\"modulus\":\"%llu\",\"C\":\"%llu\",\"A\":\"%llu\",\"linear_roots\":%zu,\"parameters\":[",k,m,(unsigned long long)modulus,(unsigned long long)C,(unsigned long long)A,roots.size());
        for(size_t k=0;k<pairs.size();k++){if(k)std::printf(",");std::printf("[\"%llu\",\"%llu\"]",(unsigned long long)pairs[k].first,(unsigned long long)pairs[k].second);}
        std::printf("]}\n");return 0;}
    return 1;
}
