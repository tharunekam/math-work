#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std; using U=__uint128_t;
int p,n,best; unsigned long long nodes;vector<int>C,sol,cur;vector<array<int,3>> qu[128];vector<array<int,2>> tr[128];
int mod(int x){x%=p;return x<0?x+p:x;}int pop(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}int first(U x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}U bit(int i){return U(1)<<i;}
// g records all pair exclusions caused by selected vertices; each color is an independent set in this compatibility graph.
void dfs(U cand,const array<U,128>&g,U selected){nodes++;if((int)cur.size()>best){best=cur.size();sol=cur;}if(cur.size()+pop(cand)<=best)return;
 int order[128],colors[128],cnt=0,col=0;U rem=cand;while(rem){col++;U q=rem;while(q){int x=first(q);U b=bit(x);order[cnt]=x;colors[cnt++]=col;rem&=~b;q&=~(b|g[x]);}}
 for(int k=cnt-1;k>=0;k--){if(cur.size()+colors[k]<=best)return;int x=order[k];U b=bit(x);cand&=~b;U next=cand&g[x];if(cur.size()+1+pop(next)<=best)continue;auto h=g;for(auto a:tr[x]){h[a[0]]&=~bit(a[1]);h[a[1]]&=~bit(a[0]);}for(auto a:qu[x]){int chosen=0,other[3],count=0;for(int j:a){if(selected&bit(j))chosen++;else other[count++]=j;}if(chosen==1){h[other[0]]&=~bit(other[1]);h[other[1]]&=~bit(other[0]);}}cur.push_back(x);dfs(next,h,selected|b);cur.pop_back();}}
int main(int argc,char**argv){int lo=argc>1?atoi(argv[1]):7,hi=argc>2?atoi(argv[2]):113;for(p=lo;p<=hi;p++){bool prime=p>1;for(int j=2;j*j<=p;j++)if(p%j==0)prime=false;if(!prime)continue;vector<int>sq(p);for(int j=0;j<p;j++)sq[j*j%p]=1;int nonsq=2;while(sq[nonsq])nonsq++;for(int delta:{1,nonsq}){C.clear();sol.clear();cur.clear();nodes=0;best=0;for(int i=0;i<128;i++){qu[i].clear();tr[i].clear();}vector<int>ix(p,-1);for(int t=0;t<p;t++)if(!sq[mod(t*t-4*delta)]){ix[t]=C.size();C.push_back(t);}n=C.size();assert(n<128);vector<array<int,3>>tt;vector<array<int,4>>qq;for(int a=0;a<p;a++)for(int d=1;d<p;d++){array<int,3>t={ix[a],ix[mod(a+d)],ix[mod(a+2*d)]};sort(t.begin(),t.end());if(t[0]>=0)tt.push_back(t);array<int,4>q={ix[a],ix[mod(a+d)],ix[mod(a+3*d)],ix[mod(a+4*d)]};sort(q.begin(),q.end());if(q[0]>=0)qq.push_back(q);}sort(tt.begin(),tt.end());tt.erase(unique(tt.begin(),tt.end()),tt.end());sort(qq.begin(),qq.end());qq.erase(unique(qq.begin(),qq.end()),qq.end());for(auto t:tt)for(int i=0;i<3;i++)tr[t[i]].push_back({t[(i+1)%3],t[(i+2)%3]});for(auto q:qq)for(int i=0;i<4;i++)qu[q[i]].push_back({q[(i+1)%4],q[(i+2)%4],q[(i+3)%4]});U all=bit(n)-1;array<U,128>g{};for(int i=0;i<n;i++)g[i]=all&~bit(i);dfs(all,g,0);printf("{\"p\":%d,\"delta\":%d,\"optimum\":%d,\"nodes\":%llu,\"witness\":[",p,delta,best,nodes);for(int i=0;i<best;i++)printf("%s%d",i?",":"",C[sol[i]]);printf("]}\n");fflush(stdout);}}}
