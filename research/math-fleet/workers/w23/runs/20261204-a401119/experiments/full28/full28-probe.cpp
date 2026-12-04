// OEIS A401119, bounded n=28 rejection search in a small quadratic tower.
// Compile: g++ -std=c++17 -O3 -Wall -Wextra -Werror -pedantic full28-probe.cpp -o full28-probe
// Pilot: timeout --signal=KILL 120s ./full28-probe full28-residual-candidates.txt benchmark 16 0 524288 100
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using U=std::uint32_t;using V=std::uint64_t;using Clock=std::chrono::steady_clock;
constexpr U m=14,n=28,q=U(1)<<m,N=U(1)<<n,A=q-1,B=q+1,M=N-1,KP=16427;
void must(bool b,const char*s){if(!b)throw std::runtime_error(s);}
U rot(U e,U k){return k==0?e:((e<<k)&M)|(e>>(n-k));}
U kraw(U a,U b){U z=0;while(b){if(b&1)z^=a;b>>=1;a<<=1;if(a&q)a^=KP;}return z;}
U kpowraw(U x,U e){U z=1;while(e){if(e&1)z=kraw(z,x);e>>=1;x=kraw(x,x);}return z;}
int deg(U p){return p?31-__builtin_clz(p):-1;}
U prem(U x,U b){while(x&&deg(x)>=deg(b))x^=b<<(deg(x)-deg(b));return x;}
U pgcd(U x,U y){while(y){U t=prem(x,y);x=y;y=t;}return x;}
struct Raw{
 U eta;
 explicit Raw(U h):eta(h){}
 U mul(U x,U y)const{U a=x&A,b=x>>m,c=y&A,d=y>>m,ac=kraw(a,c),bd=kraw(b,d);
  return (ac^kraw(eta,bd))|((kraw(a^b,c^d)^ac)<<m);}
 U pow(U x,U e)const{U z=1;while(e){if(e&1)z=mul(z,x);e>>=1;x=mul(x,x);}return z;}
 bool verify(U d,U b,U x,U y,U z)const{
  std::array<U,6> xs={x,x^1u,y,y^1u,z,z^1u};std::sort(xs.begin(),xs.end());
  if(xs.back()>=N||std::adjacent_find(xs.begin(),xs.end())!=xs.end())return false;
  for(U p:{x,y,z})if((pow(p,d)^pow(p^1u,d))!=b)return false;
  return true;
 }
};
U choose_eta(){
 must(kpowraw(2,q)==2&&pgcd(kpowraw(2,1u<<7)^2,KP)==1&&pgcd(kpowraw(2,4)^2,KP)==1,"GF14 Rabin check");
 must(kpowraw(2,A)==1,"GF14 generator final");
 for(U p:{3u,43u,127u})must(kpowraw(2,A/p)!=1,"GF14 generator proper factor");
 for(U x=1;x<q;x++){U t=x,tr=0;for(U k=0;k<m;k++){tr^=t;t=kraw(t,t);}if(tr==1)return x;}
 throw std::runtime_error("no trace-one element");
}
struct Field{
 U eta,torus_generator=0,generator=0;Raw ref;
 std::vector<U> ke,kl,sq,esq,inv,sqrtK,te,tk,tv;
 explicit Field(U h):eta(h),ref(h),ke(2*A),kl(q),sq(q),esq(q),inv(q),sqrtK(q),te(B),tk(65536),tv(65536){
  U x=1;for(U e=0;e<A;e++){ke[e]=ke[e+A]=x;kl[x]=e;x=kraw(x,2);}must(x==1,"subfield cycle");
  for(U a=1;a<q;a++){sq[a]=ke[2*kl[a]];esq[a]=kraw(eta,sq[a]);inv[a]=ke[A-kl[a]];sqrtK[a]=ke[U(V(kl[a])*(q/2)%A)];}
  must(ref.pow(q,q)==(q^1u)&&(ref.mul(q,q)^q^eta)==0,"tower relation/conjugation");
  for(U a=q;a<q+1024&&!torus_generator;a++){U t=ref.pow(a,A);
   if(ref.pow(t,B)==1&&ref.pow(t,B/5)!=1&&ref.pow(t,B/29)!=1&&ref.pow(t,B/113)!=1)torus_generator=t;}
  must(torus_generator!=0,"no full-order torus generator");
  U t=1;for(U j=0;j<B;j++){te[j]=t;U h0=hash(t);while(tk[h0]){must(tk[h0]!=t,"short torus cycle");h0=(h0+1)&65535;}
   tk[h0]=t;tv[h0]=j;t=ref.mul(t,torus_generator);}
  must(t==1,"torus cycle closure");generator=scalar(2,torus_generator);
  must(ref.pow(generator,M)==1,"product generator final");
  for(U p:{3u,5u,29u,43u,113u,127u})must(ref.pow(generator,M/p)!=1,"product generator order");
  // Check the CRT map and components on every element of both small groups.
  for(U j=0;j<B;j++)must(logarithm(te[j])==crt(0,j),"torus CRT");
  for(U j=0;j<A;j++)must(logarithm(ke[j])==crt(j,0),"subfield CRT");
 }
 static U hash(U z){z^=z>>16;z*=0x7feb352du;z^=z>>15;return z&65535;}
 U kmul(U x,U y)const{return x&&y?ke[kl[x]+kl[y]]:0;}
 U scalar(U y,U x)const{return kmul(y,x&A)|(kmul(y,x>>m)<<m);}
 static U crt(U a,U c){U delta=(c+B-a)%B,t=U(V(delta)*(q/2)%B);U e=a+A*t;must(e<M&&e%A==a&&e%B==c,"CRT residue mismatch");return e;}
 U logarithm(U x)const{must(x!=0,"zero has no log");U a=x&A,b=x>>m,y=sqrtK[sq[a]^kmul(a,b)^esq[b]],z=scalar(inv[y],x);
  U j=hash(z);while(tk[j]&&tk[j]!=z)j=(j+1)&65535;must(tk[j]==z,"missing norm-one element");return crt(kl[y],tv[j]);}
 U fromlog(U e)const{return scalar(ke[e%A],te[e%B]);}
 U square(U x)const{U b=x>>m;return(sq[x&A]^esq[b])|(sq[b]<<m);}
};
struct Input{U x,e1,e2;};
std::vector<Input> inputs(const Field& f,U limit){std::vector<Input> result;result.reserve(limit);
 for(U ord=0;result.size()<limit;ord++){
  U j=U(V(ord)*0x009e3779u)&((1u<<27)-1),x=j<<1;if(x<2)continue;
  U e1=f.logarithm(x),e2=f.logarithm(x^1u);
  must(f.fromlog(e1)==x&&f.fromlog(e2)==(x^1u)&&f.fromlog(rot(e1,1))==f.square(x),"input round trip/Frobenius");
  result.push_back({x,e1,e2});
 }return result;}
struct Slot{U key=0,x=0,y=0;};
struct Out{bool rejected=false;U checked=0,b=0,x=0,y=0,z=0;};
struct Scout{
 const Field& f;const std::vector<Input>& in;std::vector<Slot> slots;std::vector<U> kp,tp;U mask;
 Scout(const Field& ff,const std::vector<Input>& ii):f(ff),in(ii),kp(A),tp(B){U cap=1;while(cap<2*ii.size()+2)cap<<=1;slots.resize(cap);mask=cap-1;}
 U at(U e)const{return f.scalar(kp[e%A],tp[e%B]);}
 bool add(U logb,U x,Out&o){U key=logb+1,h=(logb*0x9e3779b1u)&mask;
  while(slots[h].key&&slots[h].key!=key)h=(h+1)&mask;
  auto &s=slots[h];if(!s.key){s={key,x,N};return false;}if(s.x==x||s.y==x)return false;
  if(s.y==N){s.y=x;return false;}o.rejected=true;o.b=f.fromlog(logb);o.x=s.x;o.y=s.y;o.z=x;return true;}
 Out scan(U d){
  std::fill(slots.begin(),slots.end(),Slot{});for(U j=0;j<A;j++)kp[j]=f.ke[U(V(j)*d%A)];for(U j=0;j<B;j++)tp[j]=f.te[U(V(j)*d%B)];
  Out o;for(auto t:in){o.checked++;
   U b=at(t.e1)^at(t.e2);must(b!=0,"zero perm derivative");U bl=f.logarithm(b),best=bl,kbest=0,z=bl;
   for(U k=1;k<n;k++){z=rot(z,1);if(z<best){best=z;kbest=k;}}
   U x0=f.fromlog(rot(t.e1,kbest))&~1u;if(add(best,x0,o))break;
   // Every proper output field degree divides 14 or 4.
   if(rot(bl,14)==bl||rot(bl,4)==bl){z=bl;for(U k=0;k<n;k++,z=rot(z,1))if(k!=kbest&&z==best)if(add(best,f.fromlog(rot(t.e1,k))&~1u,o))break;if(o.rejected)break;}
  }
  if(o.rejected)must(f.ref.verify(d,o.b,o.x,o.y,o.z),"independent full-power witness failure");
  return o;
 }
};
U number(const std::string&s){size_t j=0;auto v=std::stoull(s,&j);must(j==s.size()&&v<=(1ull<<32)-1,"bad integer");return U(v);}
int main(int argc,char**argv)try{
 must(argc==7,"usage: candidates benchmark|shard count id sample_limit soft_wall");
 std::ifstream file(argv[1]);std::vector<U> ds;U d;while(file>>d){
  must(d>0&&d<M&&std::gcd(d,M)==1&&(ds.empty()||ds.back()<d),"invalid candidate");ds.push_back(d);}
 must(file.eof()&&ds.size()==20384,"candidate length");
 std::string mode=argv[2];U count=number(argv[3]),id=number(argv[4]),limit=number(argv[5]),wall=number(argv[6]);
 must(count>0&&count<=ds.size()&&id<count&&limit>0&&limit<=(1u<<20)&&wall>0&&wall<=3600,"bad bounds");
 std::vector<U> idx;if(mode=="benchmark"){must(id==0,"bad benchmark id");for(U j=0;j<count;j++)idx.push_back(U(V(2*j+1)*ds.size()/(2*count)));}
 else if(mode=="shard"){for(U j=id;j<ds.size();j+=count)idx.push_back(j);}else throw std::runtime_error("bad mode");
 auto start=Clock::now();auto secs=[&](){return std::chrono::duration<double>(Clock::now()-start).count();};
 Field f(choose_eta());auto samples=inputs(f,limit);Scout scout(f,samples);
 std::cout<<"# schema\tA401119-full28-probe-v1\n# subfield_poly\t"<<KP<<"\n# eta\t"<<f.eta<<"\n# torus_generator\t"<<f.torus_generator<<"\n# product_generator\t"<<f.generator<<"\n# mode\t"<<mode<<"\n# count\t"<<count<<"\n# id\t"<<id<<"\n# sample_limit\t"<<limit<<"\n# soft_wall\t"<<wall<<"\n# input_multiplier\t10368889\n# setup_seconds\t"<<secs()<<"\nindex\texponent\tstatus\tpairs_checked\toutput\tpair_x\tpair_y\tpair_z\n";
 U done=0,reject=0;V total=0;for(U idx0:idx){if(secs()>=wall)break;Out o=scout.scan(ds[idx0]);done++;reject+=o.rejected;total+=o.checked;
  std::cout<<idx0<<'\t'<<ds[idx0]<<'\t'<<(o.rejected?"REJECT_VERIFIED":"UNRESOLVED_AFTER_SAMPLE")<<'\t'<<o.checked<<'\t'<<o.b<<'\t'<<o.x<<'\t'<<o.y<<'\t'<<o.z<<'\n'<<std::flush;}
 std::cout<<"# scheduled\t"<<idx.size()<<"\n# processed\t"<<done<<"\n# rejected\t"<<reject<<"\n# unresolved_after_sample\t"<<done-reject<<"\n# unprocessed\t"<<idx.size()-done<<"\n# pairs_evaluated\t"<<total<<"\n# elapsed_seconds\t"<<secs()<<'\n';
 return done==idx.size()?0:3;
}catch(const std::exception& ex){std::cerr<<"error: "<<ex.what()<<'\n';return 2;}
