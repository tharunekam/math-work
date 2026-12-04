// n=32 necessary trace-one slice test; no 2^32-sized table.
// Usage: full32-slice full32-slopes.tsv pilot|shard count id soft_seconds
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using U=std::uint32_t;using V=std::uint64_t;using Clock=std::chrono::steady_clock;
constexpr U m=16,q=65536,A=65535,B=65537,KP=65581;
constexpr V M=4294967295ull;
void ck(bool b,const char*s){if(!b)throw std::runtime_error(s);}
U km(U x,U y){U z=0;while(y){if(y&1)z^=x;y>>=1;x<<=1;if(x&q)x^=KP;}return z;}
U kp(U x,U e){U z=1;while(e){if(e&1)z=km(z,x);e>>=1;x=km(x,x);}return z;}
int deg(U p){return p?31-__builtin_clz(p):-1;}
U rem(U x,U y){while(x&&deg(x)>=deg(y))x^=y<<(deg(x)-deg(y));return x;}
U gcdp(U x,U y){while(y){U t=rem(x,y);x=y;y=t;}return x;}
struct Raw{
 U eta;
 U mul(U x,U y)const{U a=x&A,b=x>>16,c=y&A,d=y>>16,ac=km(a,c),bd=km(b,d);return(ac^km(eta,bd))|((km(a^b,c^d)^ac)<<16);}
 U pow(U x,V e)const{U z=1;while(e){if(e&1)z=mul(z,x);e>>=1;x=mul(x,x);}return z;}
 bool verify(U d,U b,U x,U y,U z)const{std::array<U,6> v={x,x^1u,y,y^1u,z,z^1u};std::sort(v.begin(),v.end());
  if(std::adjacent_find(v.begin(),v.end())!=v.end())return false;
  for(U t:{x,y,z})if((pow(t,d)^pow(t^1u,d))!=b)return false;
  return true;}
};
U eta_value(){ck(kp(2,q)==2&&gcdp(kp(2,256)^2,KP)==1,"GF16 Rabin");
 for(U p:{3u,5u,17u,257u})ck(kp(2,A/p)!=1,"GF16 generator");
 for(U h=1;h<q;h++){U t=h,tr=0;for(U i=0;i<16;i++){tr^=t;t=km(t,t);}if(tr==1)return h;}throw std::runtime_error("no trace one");}
struct Field{
 U eta,torus;Raw raw;
 std::vector<U> ke,kl,inv,sq,esq,circle,trace,lifted,basecount,bx,by;
 Field():eta(eta_value()),torus(0),raw{eta},ke(2*A),kl(q),inv(q),sq(q),esq(q),circle(B),trace(B),lifted(B),basecount(q),bx(q),by(q){
  U x=1;for(U i=0;i<A;i++){ke[i]=ke[i+A]=x;kl[x]=i;x=km(x,2);}ck(x==1,"base cycle");
  for(U a=1;a<q;a++){inv[a]=ke[A-kl[a]];sq[a]=ke[2*kl[a]];esq[a]=km(eta,sq[a]);}
  ck(raw.pow(q,q)==(q^1u)&&(raw.mul(q,q)^q^eta)==0,"bad quadratic extension");
  for(U h=q;h<q+32&&!torus;h++){U w=raw.pow(h,A);if(w!=1&&raw.pow(w,B)==1)torus=w;}
  ck(torus!=0,"torus generator");
  U w=1;for(U j=0;j<B;j++){ck(j==0||w!=1,"short norm-one cycle");circle[j]=w;trace[j]=w>>16;w=raw.mul(w,torus);}ck(w==1,"norm-one cycle incomplete");
  std::vector<unsigned char> seen(q),seenPair(q/2);
  for(U j=1;j<=q/2;j++){
   U h=trace[j],w0=circle[j];ck(h&&trace[B-j]==h,"bad relative trace");
   ck(!seen[h],"duplicate circle pair");seen[h]=1;
   U abs=0,t=inv[h];for(U k=0;k<16;k++){abs^=t;t=sq[t];}ck(abs==1,"H membership");
   U z=square(w0),x0=inverse(z^1u),p=x0&~1u;ck((x0>>16)==1&&((p&A)>>1)<seenPair.size(),"bad lift");
   ck(!seenPair[(p&A)>>1],"duplicate lifted pair");seenPair[(p&A)>>1]=1;
   ck(raw.mul(x0,z)==(x0^1u),"bad ratio");lifted[j]=p;
  }
  for(U x0=0;x0<q;x0+=2){U b=inv[x0]^inv[x0^1u],c=basecount[b]++;ck(c<2,"base inverse exceeded four");if(!c)bx[b]=x0;else by[b]=x0;}
  ck(basecount[1]==2&&basecount[0]==0,"inverse exceptional fibers");
  for(U b=2;b<q;b++){U abs=0,t=inv[b];for(U k=0;k<m;k++){abs^=t;t=sq[t];}ck(basecount[b]==(abs?0u:1u),"base inverse trace law");}
 }
 U kmul(U x,U y)const{return x&&y?ke[kl[x]+kl[y]]:0;}
 U square(U x)const{U a=x&A,b=x>>16;return(sq[a]^esq[b])|(sq[b]<<16);}
 U inverse(U x)const{ck(x!=0,"zero inverse");U a=x&A,b=x>>16,nrm=sq[a]^kmul(a,b)^esq[b];return kmul(a^b,inv[nrm])|(kmul(b,inv[nrm])<<16);}
};
struct Row{U idx,s,d;};
int main(int argc,char**argv)try{
 ck(argc==6,"usage: slopes.tsv pilot|shard count id soft_seconds");std::ifstream f(argv[1]);std::string line;std::getline(f,line);ck(line=="s\tnormalized_exponent\tfrobenius_representatives\tequivalent_slopes","schema");
 std::vector<Row> input;U s,d;std::string r,e;while(f>>s>>d>>r>>e){ck(s>1&&s<B&&(input.empty()||input.back().s<s),"bad slope");ck(d%A==A-1&&d%B==B-s,"wrong normalized exponent");input.push_back({U(input.size()),s,d});}
 ck(f.eof()&&input.size()==16384,"inventory length");std::string mode=argv[2];U count=std::stoul(argv[3]),id=std::stoul(argv[4]),wall=std::stoul(argv[5]);ck(count>0&&id<count&&wall>0&&wall<=3600,"invalid arguments");
 std::vector<Row> work;
 if(mode=="pilot"){ck(count==128&&id==0,"pilot is exactly128 slopes including inverse control");work.push_back({0xffffffffu,1,U(M-1)});
  std::set<U> is;for(auto x:input)if(x.s==2||x.s==3||x.s==256)is.insert(x.idx);
  for(U j=0;j<124;j++)is.insert(U((V(2*j+1)*input.size())/248));
  for(U i=0;is.size()<127;++i)is.insert(i);
  ck(is.size()==127,"pilot arithmetic");for(U i:is)work.push_back(input[i]);
 }else if(mode=="shard"){ck(count<=input.size(),"bad shard count");for(U i=id;i<input.size();i+=count)work.push_back(input[i]);}
 else throw std::runtime_error("bad mode");
 auto t0=Clock::now();auto secs=[&](){return std::chrono::duration<double>(Clock::now()-t0).count();};Field F;
 std::vector<U> c(q),x(q),y(q);U done=0,rej=0;V tested=0;
 std::cout<<"# schema\tA401119-n32-trace1-v1\n# mode\t"<<mode<<"\n# count\t"<<count<<"\n# id\t"<<id<<"\n# soft_seconds\t"<<wall<<"\n# subfield_poly\t"<<KP<<"\n# eta\t"<<F.eta<<"\n# torus_generator\t"<<F.torus<<"\n# setup_seconds\t"<<secs()<<"\nindex\tslope\texponent\tstatus\ttrace_pairs_checked\tbase_pairs_at_b\toutput\tpair_x\tpair_y\tpair_z\n";
 for(auto row:work){if(secs()>=wall)break;c=F.basecount;x=F.bx;y=F.by;U checked=0,bout=0,xout=0,yout=0,zout=0,base=0;bool bad=false;
  for(U j=1;j<=q/2;j++){checked++;U v=F.trace[j],w=F.trace[U(V(j)*row.s%B)],b=F.kmul(v,w),p=F.lifted[j];ck(b!=0,"zero trace output for a unit slope");U old=c[b]++;
   if(old==0)x[b]=p;else if(old==1)y[b]=p;else{ck(F.raw.verify(row.d,b,x[b],y[b],p),"full tower verification failed");bout=b;xout=x[b];yout=y[b];zout=p;base=F.basecount[b];bad=true;break;}}
  if(row.s==1)ck(!bad&&checked==q/2,"known inverse control failed");
  done++;rej+=bad;tested+=checked;std::cout<<row.idx<<'\t'<<row.s<<'\t'<<row.d<<'\t'<<(bad?"REJECT_VERIFIED":"UNRESOLVED_AFTER_COMPLETE_SLICE")<<'\t'<<checked<<'\t'<<base<<'\t'<<bout<<'\t'<<xout<<'\t'<<yout<<'\t'<<zout<<'\n';
 }
 std::cout<<"# scheduled\t"<<work.size()<<"\n# processed\t"<<done<<"\n# rejected\t"<<rej<<"\n# unresolved_after_slice\t"<<done-rej<<"\n# unprocessed\t"<<work.size()-done<<"\n# trace_pairs_evaluated\t"<<tested<<"\n# elapsed_seconds\t"<<secs()<<'\n';return done==work.size()?0:3;
}catch(const std::exception& e){std::cerr<<"error: "<<e.what()<<'\n';return 2;}
