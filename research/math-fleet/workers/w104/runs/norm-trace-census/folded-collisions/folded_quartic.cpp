// Find three distinct unordered inputs for one prescribed normalized output parameter C.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <stdexcept>
using U=std::uint32_t;
using K=std::uint64_t;
using E=unsigned __int128;
U p,B,BM,red,j;
K q,mask,C;
std::vector<U> logs,exps,fs,sol,trace,minshift,rot;
U bm(U a,U b){return a&&b?exps[logs[a]+logs[b]]:0;}
U bi(U a){return exps[BM-logs[a]];}
K pack(U a,U b){return a|(K(b)<<p);}
K bit2(){return (K(1)<<(2*p))-1;}
K smallmul(K x,K y){U a=x&BM,b=x>>p,c=y&BM,d=y>>p,ac=bm(a,c),bd=bm(b,d);return pack(ac^bd,bm(a^b,c^d)^ac);}
K timesu(K x){return pack(x>>p,(x&BM)^(x>>p));}
K smallsq(K x){U a=x&BM,b=x>>p,bb=bm(b,b);return pack(bm(a,a)^bb,bb);}
K smallinv(K x){U a=x&BM,b=x>>p,n=bm(a,a^b)^bm(b,b),s=bi(n);return pack(bm(a^b,s),bm(b,s));}
K mul(K x,K y){K a=x&bit2(),b=x>>(2*p),c=y&bit2(),d=y>>(2*p),ac=smallmul(a,c),bd=smallmul(b,d);return (ac^timesu(bd))|((smallmul(a^b,c^d)^ac)<<(2*p));}
K sq(K x){K b=smallsq(x>>(2*p));return (smallsq(x&bit2())^timesu(b))|(b<<(2*p));}
K inv(K x){if(!x)throw std::runtime_error("zero denominator");K a=x&bit2(),b=x>>(2*p),i=smallinv(smallmul(a,a^b)^timesu(smallsq(b)));return smallmul(a^b,i)|(smallmul(b,i)<<(2*p));}
K F(K x){return K(fs[x&BM])|(K(fs[(x>>p)&BM])<<p)|(K(fs[(x>>(2*p))&BM])<<(2*p))|(K(fs[x>>(3*p)])<<(3*p));}
K root(K x){for(U i=1;i<4*p;i++)x=sq(x);return x;}
U rf(U a,U k){return a?exps[(K(logs[a])*rot[k])%BM]:0;}
K rotate(K x,U k){return K(rf(x&BM,k))|(K(rf((x>>p)&BM,k))<<p)|(K(rf((x>>(2*p))&BM,k))<<(2*p))|(K(rf(x>>(3*p),k))<<(3*p));}
K canonical(K x,U &k){k=0;for(U i=0;i<4;i++){U a=(x>>(p*i))&BM;if(a>1){k=minshift[a];break;}}return rotate(x,k);}
E ePack(K a,K b){return a|(E(b)<<(4*p));}
E emul(E x,E y){K a=K(x)&mask,b=K(x>>(4*p)),c=K(y)&mask,d=K(y>>(4*p)),ac=mul(a,c),bd=mul(b,d);return ePack(ac^mul(C,bd),mul(a^b,c^d)^ac);}
E epow(E x,E e){E r=1;while(e){if(e&1)r=emul(r,x);x=emul(x,x);e>>=1;}return r;}
void number(E x){std::array<char,50> a{};U n=0;do{a[n++]='0'+x%10;x/=10;}while(x);while(n)std::cout<<a[--n];}
void init(U degree,U shift){p=degree;j=shift;B=U(1)<<p;BM=B-1;q=K(1)<<(4*p);mask=q-1;C=K(1)<<(3*p);
 logs.resize(B);exps.resize(2*BM);for(red=1;red<B;red+=2){U x=1,k=0;do{logs[x]=k;exps[k]=exps[k+BM]=x;k++;x*=2;if(x>=B)x^=B+red;}while(x!=1&&k<BM);if(k==BM&&x==1)break;}if(red==B)throw std::runtime_error("primitive model");
 fs.resize(B);sol.resize(B);trace.resize(B);minshift.resize(B);rot.resize(p);
 U fact=1;for(U k=0;k<p;k++){rot[k]=fact;fact=16*K(fact)%BM;}
 for(U a=1;a<B;a++)fs[a]=exps[K(logs[a])*rot[j]%BM];
 for(U a=0;a<B;a++){sol[a^fs[a]]=a;U z=0,t=a;for(U i=0;i<p;i++){z^=t;t=bm(t,t);}if(z>1)throw std::runtime_error("trace");trace[a]=z;
  U best=a;for(U k=1;k<p;k++){U v=a?exps[K(logs[a])*rot[k]%BM]:0;if(v<best){best=v;minshift[a]=k;}}}
}
struct Slot{K target=0,x1=0,t1=0,x2=0,t2=0;};
K fold(K t){return t&~K(1);}
K rng;
K randomword(){K z=(rng+=0x9e3779b97f4a7c15ULL);z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return (z^(z>>31))&mask;}
void emit(K A,const std::array<std::pair<K,K>,3>& pars,K tested){
 K P=root(inv(A));E Y=ePack(0,P),y=epow(Y,E(1)<<(8*p-1));std::vector<E> xs;
 E Q=q,b=q-1-(K(1)<<(4*j)),d=b+(Q-1)*(((Q+2-b%(Q+1))*(Q/2))%(Q+1));
 for(auto [X,t]:pars){K V=X^sq(X)^C,s=t^sq(t),J=1^mul(s,inv(V));if(mul(sq(mul(F(s),X)),mul(J,F(J)))!=A)throw std::runtime_error("normalized key");
 K W=mul(mul(F(t),X),inv(t^1)),T=mul(mul(F(t)^1,X),inv(t)),den=inv(mul(P,W^T));
 E x2=ePack(mul(den,mul(P,T)),mul(den,P)),x=epow(x2,E(1)<<(8*p-1));xs.push_back(x);xs.push_back(x^1);}
 auto sorted=xs;std::sort(sorted.begin(),sorted.end());if(std::adjacent_find(sorted.begin(),sorted.end())!=sorted.end())throw std::runtime_error("overlap");for(E x:xs)if((epow(x,d)^epow(x^1,d))!=y)throw std::runtime_error("original derivative");
 std::cout<<"{\"g\":4,\"p\":"<<p<<",\"j\":"<<j<<",\"base_low\":"<<red<<",\"C\":"<<C<<",\"P\":"<<P<<",\"tested_X\":"<<tested<<",\"exponent\":\"";number(d);std::cout<<"\",\"output\":\"";number(y);std::cout<<"\",\"inputs\":[";for(U i=0;i<xs.size();i++){if(i)std::cout<<',';std::cout<<'\"';number(xs[i]);std::cout<<'\"';}std::cout<<"]}\n";
}
int main(int argc,char** argv){if(argc!=6)return 3;U p0=std::stoul(argv[1]),j0=std::stoul(argv[2]),bits=std::stoul(argv[3]);rng=std::stoull(argv[4]);K limit=std::stoull(argv[5]);if((p0!=3&&p0!=5&&p0!=7&&p0!=11&&p0!=13)||!j0||j0>=p0||bits<8||bits>24)return 3;init(p0,j0);std::vector<Slot> slots(U(1)<<bits);
 for(K i=1;i<=limit;i++){K X=randomword();if(X<2)continue;K L=X^mul(C,inv(X));if(!L)continue;K t0=0;bool good=true;for(U k=0;k<4;k++){U a=(L>>(p*k))&BM;if(trace[a]){good=false;break;}t0|=K(sol[a])<<(p*k);}if(!good)continue;K V=sq(X)^X^C,iv=inv(V);
 for(U si=0;si<8;si++){K t=t0^(K(si&1)<<p)^(K((si>>1)&1)<<(2*p))^(K((si>>2)&1)<<(3*p));if(t<2)continue;K s=sq(t)^t,J=1^mul(s,iv);K A=mul(sq(mul(F(s),X)),mul(J,F(J)));if(!A)throw std::runtime_error("zero p");
 U k;K key=canonical(A,k);K hash=key;hash=(hash^(hash>>27))*0x3c79ac492ba7b653ULL;hash=(hash^(hash>>33))*0x1c69b3f74ac4ae35ULL;Slot &v=slots[(hash^(hash>>27))&(slots.size()-1)];
 if(v.target&&v.target!=key)continue;K xx=rotate(X,k),tt=fold(rotate(t,k));if(!v.target){v={key,xx,tt,0,0};continue;}if(v.x1==xx&&v.t1==tt)continue;if(!v.x2){v.x2=xx;v.t2=tt;continue;}if(v.x2==xx&&v.t2==tt)continue;
 emit(key,{{{v.x1,v.t1},{v.x2,v.t2},{xx,tt}}},i);return 0;}
 }return 2;}
