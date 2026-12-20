#include <array>
#include <vector>
#include <map>
#include <iostream>
#include <algorithm>
using namespace std;
using U=__uint128_t; using V=array<int,5>; using Q=array<int,15>;
vector<V> pts; vector<U> masks; vector<Q> outer; vector<int> axes; array<U,15> tests;
int pc(U a){return __builtin_popcountll((unsigned long long)a)+__builtin_popcountll((unsigned long long)(a>>64));}
int dot(V a,V b){int s=0;for(int i=0;i<5;i++)s+=a[i]*b[i];return s%3;}
int mod(int a){return (a%3+3)%3;}
U hyp(V a){U m=0;for(int j=0;j<121;j++)if(!dot(a,pts[j]))m|=U(1)<<j;return m;}
Q moment(U s,int n){Q q{};int d[5];for(int i=0;i<5;i++)d[i]=mod(n-pc(s&tests[i]));int k=0,t=5;for(int i=0;i<5;i++)for(int j=i;j<5;j++)q[k++]=i==j?d[i]:mod(2*(n-pc(s&tests[t++])-d[i]-d[j]));return q;}
Q add(Q a,Q b){for(int i=0;i<15;i++)a[i]=(a[i]+b[i])%3;return a;}
int rankdet(Q q,int &det){int a[5][5],k=0;for(int i=0;i<5;i++)for(int j=i;j<5;j++)a[i][j]=a[j][i]=q[k++];int r=0;det=1;for(int c=0;c<5;c++){int p=r;while(p<5&&!a[p][c])p++;if(p==5)continue;if(p!=r){for(int j=0;j<5;j++)swap(a[p][j],a[r][j]);det=mod(-det);}int v=a[r][c];det=mod(det*v);for(int j=c;j<5;j++)a[r][j]=mod(v*a[r][j]);for(int i=r+1;i<5;i++){int w=a[i][c];for(int j=c;j<5;j++)a[i][j]=mod(a[i][j]-w*a[r][j]);}r++;}if(r<5)det=0;return r;}
map<Q,vector<vector<int>>> singles,pairs,triples;
struct Stats{long long normalized=0,size=0,rankOK=0,outside=0,oneInside=0,detOK=0;};
map<int,Stats> hist;
void visit(U s,int r,int o){hist[0].normalized++;int n=pc(s);if(o==5&&n!=56)return;if(o==7&&n!=58&&n!=54&&n!=50)return;if(o==9&&n!=56&&n!=52)return;auto &h=hist[n];h.size++;int c=(60-n)/2;Q q=moment(s,n);int det;int rank=rankdet(q,det);if(rank>c)return;h.rankOK++;if(c==5){if(rank<5||det==1)h.detOK++;return;}if(c==4)return;auto &m=c==1?singles:c==2?pairs:triples;auto it=m.find(q);if(it==m.end())return;bool out=false,one=false;for(auto &v:it->second){int j=0;for(int p:v)j+=int((s>>p)&1);out|=j==0;one|=j==1;}h.outside+=out;h.oneInside+=one;}
void go(const vector<int>&p,int pos,int left,U s,int r,int o){if(!left){visit(s,r,o);return;}for(int i=pos;i<=(int)p.size()-left;i++)go(p,i+1,left-1,s^masks[p[i]],r,o);}
int main(){for(int i=1;i<243;i++){int z=i;V a{};for(int j=0;j<5;j++){a[j]=z%3;z/=3;}int f=0;while(!a[f])f++;if(a[f]==1)pts.push_back(a);}for(int i=0;i<121;i++){V a=pts[i];masks.push_back(hyp(a));if(count(a.begin(),a.end(),0)==4)axes.push_back(i);Q q{};int t=0;for(int j=0;j<5;j++)for(int k=j;k<5;k++)q[t++]=a[j]*a[k]%3;outer.push_back(q);singles[q].push_back({i});}for(int i=0;i<5;i++)tests[i]=masks[axes[i]];int t=5;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){V a{};a[i]=a[j]=1;tests[t++]=hyp(a);}for(int i=0;i<121;i++)for(int j=i+1;j<121;j++){Q q=add(outer[i],outer[j]);pairs[q].push_back({i,j});for(int k=j+1;k<121;k++)triples[add(q,outer[k])].push_back({i,j,k});}
for(int o:{5,7,9})for(int r=3;r<=5;r++){if(o> (r==3?13:r==4?40:121))continue;hist.clear();vector<int> p;U s=0;for(int i=0;i<r;i++)s^=masks[axes[i]];for(int i=0;i<121;i++)if(find(axes.begin(),axes.end(),i)==axes.end()&&all_of(pts[i].begin()+r,pts[i].end(),[](int x){return x==0;}))p.push_back(i);go(p,0,o-r,s,r,o);cout<<"o="<<o<<" rank="<<r<<" normalized="<<hist[0].normalized<<"\n";for(auto [n,h]:hist)if(n)cout<<"  S="<<n<<" size="<<h.size<<" rankOK="<<h.rankOK<<" outside="<<h.outside<<" oneInside="<<h.oneInside<<" detOK="<<h.detOK<<"\n";}}
