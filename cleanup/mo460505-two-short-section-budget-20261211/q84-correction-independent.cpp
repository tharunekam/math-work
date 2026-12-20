#include <array>
#include <vector>
#include <unordered_map>
#include <iostream>
#include <algorithm>
using namespace std;
using U=__uint128_t;using V=array<int,5>;using M=array<int,15>;
vector<V> p;vector<U> H;vector<M> A;vector<int> basis,rest;unordered_map<int,vector<array<int,2>>> pairs;
int pop(U x){return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64));}
int code(M a){int r=0;for(int x:a)r=3*r+x%3;return r;}
M sum(M a,M b){for(int i=0;i<15;i++)a[i]=(a[i]+b[i])%3;return a;}
M minusM(M a,M b){for(int i=0;i<15;i++)a[i]=(a[i]+3-b[i])%3;return a;}
M moment(U S){M a{};while(S){unsigned long long lo=S;int j=lo?__builtin_ctzll(lo):64+__builtin_ctzll((unsigned long long)(S>>64));S&=S-1;for(int i=0;i<15;i++)a[i]+=A[j][i];}for(int &x:a)x%=3;return a;}
long long visited=0,card=0,match=0,outside=0,oneInside=0;
void check(U S,int n){visited++;if(pop(S)!=n)return;card++;M q=moment(S);if(n==56){auto it=pairs.find(code(q));if(it==pairs.end())return;match++;bool a=false,b=false;for(auto v:it->second){int j=int((S>>v[0])&1)+int((S>>v[1])&1);a|=j==0;b|=j==1;}outside+=a;oneInside+=b;return;}vector<int> c;for(int i=0;i<121;i++)if(!((S>>i)&1))c.push_back(i);for(int i=0;i<(int)c.size();i++)for(int j=i+1;j<(int)c.size();j++)for(int k=j+1;k<(int)c.size();k++){int a=c[i],b=c[j],d=c[k];auto it=pairs.find(code(minusM(q,sum(sum(A[a],A[b]),A[d]))));if(it==pairs.end())continue;for(auto v:it->second)if(v[0]!=a&&v[0]!=b&&v[0]!=d&&v[1]!=a&&v[1]!=b&&v[1]!=d&&!((S>>v[0])&1)&&!((S>>v[1])&1)){match++;return;}}}
void go(int pos,int left,U S,int n){if(!left){check(S,n);return;}for(int i=pos;i<=(int)rest.size()-left;i++)go(i+1,left-1,S^H[rest[i]],n);}
int main(){for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++)for(int e=0;e<3;e++){V v{a,b,c,d,e};auto it=find_if(v.begin(),v.end(),[](int x){return x!=0;});if(it!=v.end()&&*it==1)p.push_back(v);}for(int i=0;i<121;i++){V v=p[i];U m=0;for(int j=0;j<121;j++){int t=0;for(int k=0;k<5;k++)t+=v[k]*p[j][k];if(t%3==0)m|=U(1)<<j;}H.push_back(m);M a{};int t=0;for(int k=0;k<5;k++)for(int l=k;l<5;l++)a[t++]=v[k]*v[l]%3;A.push_back(a);if(count(v.begin(),v.end(),0)==4)basis.push_back(i);else rest.push_back(i);}for(int i=0;i<121;i++)for(int j=i+1;j<121;j++)pairs[code(sum(A[i],A[j]))].push_back({i,j});U S=0;for(int i:basis)S^=H[i];for(int n:{56,50}){visited=card=match=outside=oneInside=0;go(0,n==56?4:2,S,n);cout<<"S="<<n<<" normalized="<<visited<<" cardinality="<<card<<" momentMatches="<<match<<" zeroInside="<<outside<<" oneInside="<<oneInside<<"\n";}}
