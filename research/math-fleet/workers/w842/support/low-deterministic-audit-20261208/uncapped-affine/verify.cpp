#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
constexpr int N= 910000;
int spf[N], pp[N], prevpp[N];
vector<int> divisors(int n) { vector<int> d{1}; while(n>1){int p=spf[n], k=d.size(), v=1;do{n/=p;v*=p;for(int i=0;i<k;i++)d.push_back(d[i]*v);}while(n%p==0);}sort(d.begin(),d.end());return d; }
struct W {int h,r,a,b,ell,q;};
W search(int m,int c,int bound){
 for(int r=1;r<=bound;r++)for(int h=1;h<=4;h++){
  int L=m-h-r,P=c-h-r; if(L<=2)continue;
  auto ds=divisors(P);auto ld=divisors(L);
  for(int a:ds){int b=P/a;if(a<2||b<2||a>=L||b>=L)continue;
   int ell=(L+a-1)/a;if(ell>b)continue;
   int q=prevpp[ell-1];int method=0;
   if(r==1)method=1;else if(q>=2&&r<=q+1&&b<=q*q)method=2;
   else if(r==2){int cap=17,cl=3;while(cap<b){cap*=17;cl*=3;}if(ell>cl)method=3;}
   if(!method)continue;
   bool bad=false;for(int d:ld)if(d<=a&&L/d<=b){bad=true;break;}
   if(!bad)return {h,r,a,b,ell,method==1?0:method==2?q:-1};
  }
 }return {};
}
int main(){for(int i=2;i<N;i++){if(!spf[i])for(int j=i;j<N;j+=i)if(!spf[j])spf[j]=i;if(spf[i]==i)for(long long q=i;q<N;q*=i)pp[q]=i;prevpp[i]=pp[i]?i:prevpp[i-1];}
 ifstream f("input.csv");ofstream w("witnesses.csv"),u("residuals.csv");w<<"m,c,h,r,a,b,ell,q\n";u<<"m,c\n";string line;getline(f,line);assert(line=="m,c");int n=0,found=0,maxr=0;while(getline(f,line)){replace(line.begin(),line.end(),',',' ');istringstream s(line);int m,c;s>>m>>c;assert(m>=3531&&m<=14302&&c<N);assert(!search(m,c,32).r); // recheck old negative
 // r <= ell = ceil((m-h-r)/a) <= ceil((m-1-r)/2), hence 3r <= m.
 auto t=search(m,c,m/3);n++;if(t.r){assert(t.r>32&&t.q>=2);found++;maxr=max(maxr,t.r);w<<m<<','<<c<<','<<t.h<<','<<t.r<<','<<t.a<<','<<t.b<<','<<t.ell<<','<<t.q<<'\n';}else u<<m<<','<<c<<'\n';}
 assert(n==520);cout<<"pairs="<<n<<"\nnew="<<found<<"\nremaining="<<n-found<<"\nmax_r="<<maxr<<'\n';}
