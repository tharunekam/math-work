#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <set>
#include <tuple>
using I=int64_t;using W=__int128_t;
I root(W n){I r=std::sqrt((long double)n);while((W)r*r>n)--r;while((W)(r+1)*(r+1)<=n)++r;return r;}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 I U=std::stoll(argv[1]),V=std::stoll(argv[2]),tested=0,direct=0,hits=0;
 std::set<std::tuple<I,I,I>> found;auto clk=std::chrono::steady_clock::now();
 for(I u=1;u<=U;u++)for(I v=u+1;v<=V;v++){
  I X=4*u*v,first=1,last=root(X-1)+1;
  while(first<last){I l=(first+last)/2;if(l*l*(l+u+2*v)<X*v)first=l+1;else last=l;}
  for(I L=first;L*L<X;L++){
   tested++;I step=X-L*L,z=L*L*(L+u+v);
   for(I w=std::max(v+1,(z-4*L+step-1)/step);w<=(z-1)/step;w++){
    direct++;I M=z-step*w;if(8*L%M)continue;
    I ab=8*L/M,t=L+u+v+w;
    W numer=4*((W)u*v+(u+v)*w)-(W)L*L-(W)4*L*t;
    if(numer<=0 || numer%M)continue;
    I sum=numer/M;if(sum>ab+1)continue;
    W delta=(W)sum*sum-4*ab;
    if(delta<=0)continue;
    I sq=root(delta);if((W)sq*sq!=delta || (sum-sq)%2)continue;
    I a=(sum-sq)/2,b=(sum+sq)/2,c=sum+ab*t;hits++;
    if(found.emplace(a,b,c).second)std::cout<<a<<'\t'<<b<<'\t'<<c<<"\t4\t"<<u<<'\t'<<v<<'\t'<<w<<'\t'<<t<<'\n';
   }
  }
 }
 std::cerr<<"slices="<<tested<<" w_candidates="<<direct<<" integral_pairs="<<hits<<" distinct="<<found.size()<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-clk).count()<<'\n';
}
