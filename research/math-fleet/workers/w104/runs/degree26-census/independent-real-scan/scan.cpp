#include <bits/stdc++.h>
using namespace std;using U=uint32_t;using W=uint64_t; const U Q=8192,F=1u<<26,M=F-1,B=Q-1,C=Q+1;
U mul(U a,U b,U p){U r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&F)a^=p;}return r;}
U pw(U a,U e,U p){U r=1;while(e){if(e&1)r=mul(r,a,p);a=mul(a,a,p);e>>=1;}return r;}
U canon(U d){U a=d;for(int i=1;i<26;i++)a=min(a,d=(d*2)%M);return a;}
int main(){U p=0;for(U x=3;x<10000;x+=2){U z=F|x;if(pw(2,M,z)==1&&pw(2,M/3,z)!=1&&pw(2,M/2731,z)!=1&&pw(2,M/8191,z)!=1){p=z;break;}}assert(p);cerr<<"primitive p="<<p<<endl;
vector<U>E(F),L(F,UINT_MAX);U x=1;for(U i=0;i<M;i++){assert(L[x]==UINT_MAX);E[i]=x;L[x]=i;x<<=1;if(x&F)x^=p;}assert(x==1);E[M]=1;
vector<U>tor(C),pl(C);for(U i=1;i<C;i++){tor[i]=E[B*i];pl[i]=L[tor[i]^1];}
U ground[]={3,5,9,13,17,33,57,65,67,71,127,171,191,241,287,303,347,367,635,723,911,947,1243,1245,1453,1639,1691,2731,4095};
set<U> candidates;for(U b:ground)for(U d=b;d<M;d+=B)if(gcd(d,M)==1)candidates.insert(canon(d));cerr<<"candidates="<<candidates.size()<<endl;
vector<U>base(Q);for(U i=0;i<B;i++)base[i+1]=E[i*C];ofstream out("real_exclusions.tsv"),sur("real_survivors.tsv");out<<"# poly "<<p<<"\n# d output x0 x1 x2\n";sur<<"# d\n";
vector<U>head(Q),next(C),powerplus(C),count(Q),wa(Q),wb(Q);U rejected=0,retained=0;auto put=[&](U y,U x)->bool{assert(y&&L[y]%C==0);U k=L[y]/C;if(count[k]==0)wa[k]=x;else if(count[k]==1)wb[k]=x;else return false;count[k]++;return true;};
for(U d:candidates){fill(head.begin(),head.end(),0);fill(count.begin(),count.end(),0);bool bad=false;U y=0,wx=0;auto eval=[&](U x)->U{return (x?E[W(L[x])*d%M]:0)^(x^1?E[W(L[x^1])*d%M]:0);};
for(U x:base)if(!(x&1)){y=eval(x);if(!put(y,x)){bad=true;wx=x;break;}}
if(!bad)for(U i=1;i<C&&!bad;i++){U td=(W(i)*d)%C;assert(td);U v=W(pl[i])*d%M;powerplus[i]=E[v];U h=(pl[td]+M-v)%M;assert(h%C==0);U k=h/C;for(U j=head[k];j;j=next[j]){U z=tor[i]^tor[j];U xn=E[(L[tor[j]^1]+M-L[z])%M];U yy=powerplus[i]^powerplus[j];assert(yy);y=E[(L[yy]+M-W(L[z])*d%M)%M];if(!put(y,xn)){bad=true;wx=xn;break;}}next[i]=head[k];head[k]=i;}
if(bad){U k=L[y]/C;U a=wa[k],b=wb[k];assert(eval(a)==y&&eval(b)==y&&eval(wx)==y);assert((a>>1)!=(b>>1)&&(a>>1)!=(wx>>1)&&(b>>1)!=(wx>>1));out<<d<<'\t'<<y<<'\t'<<a<<'\t'<<b<<'\t'<<wx<<'\n';rejected++;}else{sur<<d<<'\n';retained++;}if((rejected+retained)%1000==0)cerr<<rejected+retained<<" reject "<<rejected<<" retain "<<retained<<endl;
}cerr<<"done "<<rejected<<" "<<retained<<endl;}
