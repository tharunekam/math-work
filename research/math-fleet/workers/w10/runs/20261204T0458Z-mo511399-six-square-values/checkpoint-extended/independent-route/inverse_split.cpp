// Enumerate integral split cubics using the regular input t and three other positive inputs.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <set>
#include <tuple>
using I = int64_t;
using W = __int128_t;
I root(W n) { I x=std::sqrt((long double)n);while((W)x*x>n)--x;while((W)(x+1)*(x+1)<=n)++x;return x; }
int main(int argc,char**argv){
 if(argc!=4)return 2;
 I T=std::stoll(argv[1]),U=std::stoll(argv[2]),V=std::stoll(argv[3]);
 I slices=0,candidates=0,integral_pair=0,constructions=0;std::set<std::tuple<I,I,I>> seen;
 auto tm=std::chrono::steady_clock::now();
 for(I t=1;t<=T;t++)for(I u=t+1;u<=U;u++)for(I v=u+1;v<=V;v++){
  ++slices;I uv=u*v,M=4*uv,L=u+v-t,minS=L+v+1;
  W four_t_constant=(W)16*t*uv*L;
  W d0=(W)M*M-four_t_constant,d4=(W)(M-4)*(M-4)-four_t_constant;
  if(d0<=0)continue;
  I s0=root(d0),den=2*t;
  I lo=std::max(minS,(M-s0-1)/den),hi=(M+s0+1)/den;
  auto range=[&](I a,I b){
   for(I S=std::max(lo,a);S<=std::min(hi,b);S++){
    ++candidates;I w=S-L;
    W N=(W)4*uv*w-(W)t*S*S;
    if(N<=0 || N>4*S || (8*S)%N)continue;
    I ab=8*S/N;
    W numer=(W)S*S-4*S*t-4*((W)uv+(u+v)*w);
    if(numer<=0 || numer%N)continue;
    I sum=numer/N;
    if(sum>ab+1)continue;
    W delta=(W)sum*sum-4*ab;
    if(delta<=0)continue;
    I r=root(delta);
    if((W)r*r!=delta || (sum-r)%2)continue;
    ++integral_pair;I A=(sum-r)/2,B=(sum+r)/2,C=sum+ab*t;
    if(!seen.emplace(A,B,C).second)continue;
    ++constructions;
    std::cout<<A<<'\t'<<B<<'\t'<<C<<"\t4\t"<<t<<'\t'<<u<<'\t'<<v<<'\t'<<w<<'\n';
   }
  };
  if(d4<=0)range(lo,hi);
  else {
   I s4=root(d4),left=(M-4-s4+1)/den+1,right=(M-4+s4-1)/den-1;
   range(lo,left);range(std::max(left+1,right),hi);
  }
 }
 auto sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-tm).count();
 std::cerr<<"slices="<<slices<<" candidate_S="<<candidates<<" integral_pair="<<integral_pair<<" distinct="<<constructions<<" seconds="<<sec<<'\n';
}
