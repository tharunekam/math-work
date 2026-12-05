// Exact full differential spectrum with imaginary coefficients grouped under Frobenius.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U=std::uint32_t;using V=std::uint64_t;
int main(int argc,char**argv){if(argc!=4)return 3;U g=std::stoul(argv[1]),h=std::stoul(argv[2]),j=std::stoul(argv[3]),m=g*h;
 if(m>15||!(m&1)||!j||j>=h)return 3;
 U q=1u<<m,M=q-1,low=1;std::vector<U> ex(2*M),lg(q);for(;low<q;low+=2){U z=1,k=0;do{lg[z]=k;ex[k]=ex[k+M]=z;k++;z*=2;if(z>=q)z^=q+low;}while(z!=1&&k<M);if(k==M&&z==1)break;}
 auto mul=[&](U x,U y){return x&&y?ex[lg[x]+lg[y]]:0u;};
 U bbase=M-(1u<<(g*j)),hex=V(bbase-1)*(q/2)%M;V d=bbase+V(M)*((V((1+q+1-bbase)%(q+1))*(q/2))%(q+1));
 std::vector<U> fr(m*q),sq(q),weight(q),shift(q),period(q),index(q),bases;
 for(U x=0;x<q;x++){U z=x,lo=x,rot=0,k=0;do{if(z<lo){lo=z;rot=k;}z=mul(z,z);k++;}while(z!=x);
 shift[x]=rot;period[x]=k;if(lo==x){index[x]=bases.size();bases.push_back(x);}sq[x]=mul(x,x);weight[x]=x?ex[V(lg[x])*hex%M]:0;
 z=x;for(U i=0;i<m;i++){fr[i*q+x]=z;z=mul(z,z);}}
 std::vector<unsigned char> count(V(bases.size())*q);U maxv=0,ymax=0;std::vector<V> pts;
 for(int pass=0;pass<2;pass++)for(U b:bases){U bs=sq[b];
  for(U a=0;a<q;a+=2){U n=sq[a]^mul(a,b)^bs,A=weight[n],B=weight[n^b^1],y0=mul(a,A^B)^B,y1=mul(b,A^B);
   for(U k=shift[y1];k<period[b];k+=period[y1]){U yb=fr[k*q+y1],ya=fr[k*q+y0]^((k&1)?yb:0),key=yb*q+ya;
    if(pass){if(key==ymax){U xb=fr[k*q+b],xa=fr[k*q+a]^((k&1)?xb:0);pts.push_back(V(xb)*q+xa);pts.push_back((V(xb)*q+xa)^1);}continue;}
    auto &hit=count[V(index[yb])*q+ya];if(hit>250)return 4;hit+=2;if(hit>maxv){maxv=hit;ymax=key;}
   }
  }
 }
 std::vector<V> hist(maxv+1);for(U yb:bases)for(U ya=0;ya<q;ya++)hist[count[V(index[yb])*q+ya]]+=period[yb];
 V nout=0,mass=0;for(U i=0;i<hist.size();i++){nout+=hist[i];mass+=i*hist[i];}if(nout!=V(q)*q||mass!=V(q)*q||pts.size()!=maxv)return 5;
 auto prod=[&](V x,V y){U a=x&M,b=x>>m,c=y&M,e=y>>m,ac=mul(a,c),bd=mul(b,e);return V(ac^bd)|(V(mul(a^b,c^e)^ac)<<m);};
 auto pw=[&](V x,V z){V r=1;while(z){if(z&1)r=prod(r,x);x=prod(x,x);z>>=1;}return r;};
 std::sort(pts.begin(),pts.end());if(std::adjacent_find(pts.begin(),pts.end())!=pts.end())return 6;for(V x:pts)if((pw(x,d)^pw(x^1,d))!=ymax)return 7;
 std::cout<<"{\"g\":"<<g<<",\"h\":"<<h<<",\"j\":"<<j<<",\"base_modulus_low\":"<<low<<",\"eta\":1,\"exponent\":"<<d<<",\"output\":"<<ymax<<",\"maximum\":"<<maxv<<",\"histogram\":{";
 bool first=true;for(U k=0;k<hist.size();k++)if(hist[k]){if(!first)std::cout<<',';first=false;std::cout<<'\"'<<k<<"\":"<<hist[k];}std::cout<<"},\"points\":[";for(U k=0;k<pts.size();k++){if(k)std::cout<<',';std::cout<<pts[k];}std::cout<<"]}\n";
}