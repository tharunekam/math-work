#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using V=array<int,4>;
V v[81]; int id(V x){return ((x[0]*3+x[1])*3+x[2])*3+x[3];}
V add(V a,V b){for(int i=0;i<4;i++)a[i]=(a[i]+b[i])%3;return a;}
V neg(V a){for(int &x:a)x=(3-x)%3;return a;}
int dot(V a,V b){int s=0;for(int i=0;i<4;i++)s+=a[i]*b[i];return s%3;}
vector<int> S,A,cap{0};bool sh[81];int bins[81][10];
map<pair<int,int>,pair<long long,int>> rows;
void score(int M,int pattern,int i,int j){int B[10][3]={};for(int k=0;k<(int)cap.size();k++){int w=1;if(pattern==0&&(k==0||k==i))w=2;if(pattern==1&&k==i)w=3;if(pattern==2&&(k==0||k==i||k==j))w=2;for(int l=0;l<10;l++)B[l][bins[cap[k]][l]]+=w;}int T=0;for(auto& b:B)T+=*min_element(b,b+3);auto &r=rows[{M,pattern}];r.first++;r.second=max(r.second,T);}
void dfs(int start){int k=cap.size();if(k>=2&&k<=6)for(int i=1;i<k;i++){score(k+2,0,i,-1);score(k+2,1,i,-1);}if(k>=3&&k<=5)for(int i=1;i<k;i++)for(int j=i+1;j<k;j++)score(k+3,2,i,j);if(k==6)return;for(int x=start;x<81;x++){bool ok=true;for(int i=0;i<k;i++){if(sh[id(add(v[x],neg(v[cap[i]])))])ok=false;for(int j=0;j<i;j++)if(id(add(add(v[x],v[cap[i]]),v[cap[j]]))==0)ok=false;}if(ok){cap.push_back(x);dfs(x+1);cap.pop_back();}}}
int main(){for(int x=0;x<81;x++){int a=x;for(int i=3;i>=0;i--){v[x][i]=a%3;a/=3;}}for(string s:{"1000","0100","0010","0001","0111","1011","1102","1120","1212","1221"}){V x;for(int i=0;i<4;i++)x[i]=s[i]-'0';S.push_back(id(x));sh[id(x)]=sh[id(neg(x))]=true;}for(int s:S){int n=0;for(int a=1;a<81;a++)if(a<id(neg(v[a]))&&dot(v[s],v[a])==0){int k=0;for(int t:S)k+=dot(v[t],v[a])==0;if(k==1){A.push_back(a);n++;}}assert(n==1);}for(int x=0;x<81;x++)for(int i=0;i<10;i++)bins[x][i]=dot(v[x],v[A[i]]);dfs(1);for(auto [k,r]:rows)cout<<k.first<<" "<<k.second<<" "<<r.first<<" "<<r.second<<"\n";}
