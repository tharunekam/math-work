// Test for an output in the relative quadratic subfield by its two basis coordinates.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=unsigned; using V=std::uint64_t;
int main(int argc,char**argv){
 if(argc!=3)throw std::runtime_error("supply g and binary modulus");
 const U g=std::stoul(argv[1]), Q=1u<<g,m=3*g,q=1u<<m,mod=std::stoul(argv[2],nullptr,0),mask=q-1;
 std::vector<U> ex(2*mask),lg(q,q),sq(q),H(q),K; std::vector<unsigned char> sub(q);
 U a=1;for(U i=0;i<mask;i++){if(lg[a]!=q)throw std::runtime_error("nonprimitive");lg[a]=i;ex[i]=ex[i+mask]=a;a<<=1;if(a&q)a^=mod;}if(a!=1)throw std::runtime_error("period");
 auto mul=[&](U x,U y)->U{return x&&y?ex[lg[x]+lg[y]]:0;};
 auto tr=[&](U x){U r=0;for(U i=0;i<m;i++){r^=x;x=mul(x,x);}return r;};
 U eta=0;for(U i=0;i<q;i++){sq[i]=mul(i,i);if(!i||lg[i]%(mask/(Q-1))==0){K.push_back(i);sub[i]=1;if(tr(i)==1&&!eta)eta=i;}if(i)H[i]=ex[(mask-(V(lg[i])*(Q+1))%mask)%mask];}
 if(K.size()!=Q||!eta)throw std::runtime_error("ground field");
 auto lm=[&](V x,V y){U a=x&mask,b=x>>m,c=y&mask,d=y>>m,bd=mul(b,d);return V(mul(a,c)^mul(eta,bd))|(V(mul(a,d)^mul(b,c)^bd)<<m);};
 auto pw=[&](V x,V k){V r=1;while(k){if(k&1)r=lm(r,x);k>>=1;x=lm(x,x);}return r;};
 V d=mask-Q;d+=V(mask)*((V(q+2-d%(q+1))*(q/2))%(q+1));
 if(d%mask!=(mask-Q)||d%(q+1)!=1)throw std::runtime_error("CRT");
 for(U b=1;b<q;b++){
   if(sub[b])continue;
   U delta=b^1,bc=mul(eta,sq[b]);
   for(U a=0;a<q;a+=2){
     U n=sq[a]^mul(a,b)^bc,nn=n^delta,s=H[n]^H[nn],B=mul(sq[b],s);
     if(!B||!sub[B])continue;
     U A=mul(sq[a]^bc,s)^H[nn];if(!sub[A])continue;
     V y2=V(A)|(V(B)<<m),y=pw(y2,V(1)<<(2*m-1)),x=V(a)|(V(b)<<m);
     std::vector<V> pts;
     for(U j=0;j<3;j++){pts.push_back(x);pts.push_back(x^1);x=pw(x,V(Q)*Q);}
     for(U u:K)for(U v:K){V z=V(u)|(V(v)<<m);if((pw(z,d)^pw(z^1,d))==y)pts.push_back(z);}
     if(pts.size()<8)continue;
     for(V z:pts)if((pw(z,d)^pw(z^1,d))!=y)throw std::runtime_error("fibre");
     std::cout<<"{\"g\":"<<g<<",\"mod\":"<<mod<<",\"eta\":"<<eta<<",\"exponent\":"<<d<<",\"output\":"<<y<<",\"inputs\":[";
     for(U i=0;i<pts.size();i++){if(i)std::cout<<",";std::cout<<pts[i];}std::cout<<"]}\n";return 0;
   }
 }
 return 1;
}
