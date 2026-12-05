#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <algorithm>
using namespace std;
using F=array<int,2>;using V=array<int,7>;using Bits=bitset<108>;
F add(F a,F b){return {(a[0]+b[0])%3,(a[1]+b[1])%3};}
F mul(F a,F b){return {(a[0]*b[0]+6-a[1]*b[1])%3,(a[0]*b[1]+a[1]*b[0])%3};}
F neg(F a){return add(a,a);}
V sum(V a,V b){for(int j=0;j<7;j++)a[j]=(a[j]+b[j])%3;return a;}
V canon(V a){for(int x:a){if(x==1)return a;if(x==2)return sum(a,a);}return a;}
Bits bad[108],third[108][108];vector<int> stackv;uint64_t visits[13]={};
bool extend(Bits R){int d=stackv.size();++visits[d];if(d==12)return true;
 while(R.count()>=12-d){int i=0;while(!R[i])++i;R.reset(i);Bits Q=R&~bad[i];for(int j:stackv)Q&=~third[i][j];stackv.push_back(i);if(extend(Q))return true;stackv.pop_back();}return false;}
int main(){vector<F> field;for(int a=0;a<3;a++)for(int b=0;b<3;b++)field.push_back({a,b});vector<F> tlist={{1,0},{0,1},{1,1},{1,2}};map<V,int> id;int n=0;
 // Direct action on (c,d,0,t) for beta=1, gamma=0, not the invariant label formula.
 for(F t:tlist)for(int d=0;d<3;d++)for(F c:field){for(F w:field){F u=mul(w,t), h=add(c,add(neg(mul(w,u)),mul(mul(mul(w,w),w),t)));V x=canon({h[0],h[1],d,u[0],u[1],t[0],t[1]});assert(id.emplace(x,n).second);}++n;}assert(n==108&&id.size()==972);
 // Enumerate each projective line once, using its two lexicographically least points (including points outside the orbit domain).
 vector<V> all;for(int a=1;a<2187;a++){int z=a;V v;for(int j=0;j<7;j++){v[j]=z%3;z/=3;}if(v==canon(v))all.push_back(v);}sort(all.begin(),all.end());assert(all.size()==1093);
 set<array<int,3>> clauses;int lines=0;
 for(int i=0;i<(int)all.size();i++)for(int j=i+1;j<(int)all.size();j++){V a=all[i],b=all[j],c=canon(sum(a,b)),d=canon(sum(a,sum(b,b)));if(c<b||d<b)continue;lines++;vector<int> labels;for(V x:{a,b,c,d}){auto it=id.find(x);if(it!=id.end())labels.push_back(it->second);}for(int x=0;x<(int)labels.size();x++)for(int y=x+1;y<(int)labels.size();y++)for(int z=y+1;z<(int)labels.size();z++){array<int,3> e={labels[x],labels[y],labels[z]};sort(e.begin(),e.end());clauses.insert(e);}}
 assert(lines==99463); // number of 2-subspaces in F3^7
 int n1=0,n2=0,n3=0;for(auto e:clauses){int a=e[0],b=e[1],c=e[2];if(a==c){++n1;continue;}if(a==b||b==c){++n2;bad[a].set(c);bad[c].set(a);}else{++n3;third[a][b].set(c);third[b][a].set(c);third[a][c].set(b);third[c][a].set(b);third[b][c].set(a);third[c][b].set(a);}}
 assert(n1==0);cout<<"projective lines "<<lines<<" clauses "<<n1<<" "<<n2<<" "<<n3<<endl;Bits R;R.set();R.reset(0);R&=~bad[0];stackv.push_back(0);bool found=extend(R);cout<<"anchored target 12 "<<found<<" visits";for(int d=1;d<=12;d++)cout<<" "<<visits[d];cout<<endl;if(found){for(int x:stackv)cout<<x<<",";cout<<endl;}return found?1:0;
}
