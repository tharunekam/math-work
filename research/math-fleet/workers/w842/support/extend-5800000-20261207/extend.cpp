// W842 affine-plane divisor certificate, independently implemented in C++.
// Mathematical source: 9774c87a05b1dda36b491f89a84f861afc1aa2d3,
// paired/large-target-sieve/affine-strip/SIX-MILLION.md and six-million.mjs.
// Construction antecedents: Stacey–Weidl and Randjelovic; original W842
// and other contributors retain their attribution. No Lean claim.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <numeric>
#include <stdexcept>
using namespace std;
using I=int64_t;
struct Set {int a; vector<I> cap; I maximum;};
int main(int argc,char**argv){
 if(argc!=4) return 2;
 const int top=stoi(argv[1]), bottom=stoi(argv[2]), width=stoi(argv[3]);
 assert(top>=bottom && bottom>=4499059 && top<5900000 && width>=1800);
 const int N=top/401+1, base=bottom-N-2;
 vector<bool> prime(N+1,true); prime[0]=prime[1]=false;
 for(int p=2;p*p<=N;++p) if(prime[p]) for(int k=p*p;k<=N;k+=p)prime[k]=false;
 vector<int> prev(N+1); for(int p=2;p<=N;++p)prev[p]=prime[p]?p:prev[p-1];
 // Sieve all candidate L once across the entire extension, not per row.
 vector<int> least(top-base+1,1201);
 for(int d=1200;d>=4;--d)for(int L=(base+d-1)/d*d;L<=top;L+=d)least[L-base]=d;
 I count=0;int rows=0,bands=0;
 cout<<"upper,lower,bands,crt_candidates\n";
 for(int e=top;e>=bottom;){
  int m=max(bottom,e-e/width);vector<Set> sets;
  for(int a=400;a<=1200;++a){
   int q=prev[(e-3)/(a+1)],start=e-q-2;
   if(start>m-2)continue;
   assert(prime[q]&&I(a)*q<start&&start>=base);
   Set s{a,vector<I>(a),0};
   for(int L=start;L<=m-2;++L){
    if(least[L-base]<=a)continue;
    int d=L%3==0?3:L%2==0?2:1;
    I cap=min({I(511)*e,I(a)*q*q-L,(I(a-d)*L-1)/d});
    // Store by g mod a, not h mod a. Query using (3*h)%a.
    int residue=(a-L%a)%a;
    s.cap[residue]=max(s.cap[residue],cap);s.maximum=max(s.maximum,cap);
   }
   sets.push_back(move(s));
  }
  I lo=I(399)*m,hi=I(511)*e,step=(hi-lo+4)/5,rowcount=0;int rowbands=0;
  for(I l=lo;l<hi;l+=step){
   I u=min(hi,l+step),first=l/3+1,last=u/3;
   struct Basis{const Set*s;vector<int>missing;};vector<Basis> choices;vector<const Set*> active;
   for(auto &s:sets)if(s.maximum>l){
    active.push_back(&s);if(!prime[s.a])continue;
    Basis b{&s,{}};for(int h=0;h<s.a;++h)if(s.cap[3*h%s.a]<u)b.missing.push_back(h);
    choices.push_back(move(b));
   }
   sort(choices.begin(),choices.end(),[](auto &x,auto &y){I a=I(x.missing.size())*y.s->a,b=I(y.missing.size())*x.s->a;return a!=b?a<b:x.s->a<y.s->a;});
   assert(choices.size()>=3);
   I period=I(choices[0].s->a)*choices[1].s->a*choices[2].s->a,coef[3];
   // Direct CRT idempotents, inverses found by finite exhaustive search.
   for(int i=0;i<3;++i){I p=choices[i].s->a,t=period/p,j=1;while(j<p&&t*j%p!=1)++j;assert(j<p);coef[i]=t*j;}
   // Sort large maxima first only to accelerate the exact final witness test.
   sort(active.begin(),active.end(),[](auto x,auto y){return x->maximum>y->maximum;});
   for(int x:choices[0].missing)for(int y:choices[1].missing)for(int z:choices[2].missing){
    I r=(x*coef[0]+y*coef[1]+z*coef[2])%period;
    I h=first+((r-first)%period+period)%period;
    for(;h<=last;h+=period){
     ++rowcount;I g=3*h;bool hit=false;
     for(auto s:active)if(s->cap[g%s->a]>=g){hit=true;break;}
     if(!hit){cerr<<"UNCOVERED "<<m<<" "<<e<<" "<<g<<"\n";return 1;}
    }
   }
   ++rowbands;
  }
  cout<<e<<','<<m<<','<<rowbands<<','<<rowcount<<'\n';count+=rowcount;bands+=rowbands;++rows;e=m-1;
 }
 cout<<"certified rows="<<rows<<" bands="<<bands<<" candidates="<<count<<"\n";
}
