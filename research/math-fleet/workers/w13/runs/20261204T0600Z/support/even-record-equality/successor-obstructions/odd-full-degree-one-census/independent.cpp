#include <boost/multiprecision/cpp_int.hpp>
#include <array>
#include <vector>
#include <iostream>
#include <numeric>
using namespace std; using boost::multiprecision::cpp_int; using U=__uint128_t;
const int W=360360,L=720720,J=24;
bool prime(int p){if(p<2)return false;for(int k=2;k*k<=p;k++)if(p%k==0)return false;return true;}
int tau(int n){int v=0;for(int k=1;k<=n;k++)v+=n%k==0;return v;}
struct Small {array<U,4> a;};
vector<Small> patterns; array<int,J> cap, a; array<U,J> H; U guards=0, ceiling=0;
vector<cpp_int> weights(73); cpp_int sum0=0,sum1=0,fac[5]={1,1,2,6,24}; long long profiles=0;
U bad(U code){return (~(ceiling-code))&guards;}
void count(U code,int k,cpp_int den,int excess){
  profiles++; int pass=0;
  for(auto &s:patterns){
    U z=code+s.a[0], b=bad(z);
    bool good=b==0;
    // Directly inspect the unique failing coordinate. No prefix/suffix bitsets.
    if(!good && !(b&(b-1))){
      int j=0; if((uint64_t)b)j=__builtin_ctzll((uint64_t)b)/4;else j=(64+__builtin_ctzll((uint64_t)(b>>64)))/4;
      if(a[j]>0 && int((z>>(4*j))&15)==cap[j]+1 && (j==0 || int((z>>(4*(j-1)))&15)<cap[j-1]))good=true;
    }
    if(!good && excess<0)for(int i=1;i<4;i++)if(!bad(code+s.a[i])){good=true;break;}
    pass+=good;
  }
  cpp_int w=weights[k]/den; if(excess<0)sum0+=w*pass;else sum1+=w*pass;
}
void enumerate(int j,U code,int k,cpp_int den,int excess){
 if(j==J){count(code,k,den,excess);return;}
 for(int x=0;x<=cap[j]+(excess<0);x++){
  a[j]=x;enumerate(j+1,code+(U(x)<<(4*j)),k+x,den*fac[x],x>cap[j]?j:excess);
 }
}
int main(){
 vector<int>P;cpp_int total=1;weights[0]=1;int N=0;
 for(int p=17;p<=L+1;p++)if(L%(p-1)==0&&prime(p)){P.push_back(p);total*=p-1;if(p>J){N++;for(int k=N;k>=0;k--)weights[k]=weights[k]*(p-25)+(k?weights[k-1]*k:cpp_int(0));}}
 for(int j=0;j<J;j++){int t=(j+3)/(2*tau(gcd(W,j+1)));cap[j]=0;while(t>=2){cap[j]++;t/=2;}H[j]=U(8)<<(4*j);guards|=H[j];ceiling|=U(cap[j]+8)<<(4*j);}
 int ps[3]={17,19,23};
 for(int x=1;x<17;x++)for(int y=1;y<19;y++)for(int z=1;z<23;z++){
  int xs[3]={x,y,z};Small s{};bool viable=false;
  for(int state=0;state<4;state++){
   for(int i=0;i<3;i++)for(int j=0;j<J;j++)if((xs[i]-1-(state==i+1)-(j+1))%ps[i]==0)s.a[state]+=U(1)<<(4*j);
   if(!bad(s.a[state]))viable=true;
  }
  if(viable)patterns.push_back(s);
 }
 enumerate(0,0,0,1,-1);
 cout<<"profiles="<<profiles<<"\nsmall_viable="<<patterns.size()<<"\nnormal="<<sum0<<"\nexcess="<<sum1<<"\nsurvivors="<<sum0+sum1<<"\ntotal="<<total<<"\n";
}
