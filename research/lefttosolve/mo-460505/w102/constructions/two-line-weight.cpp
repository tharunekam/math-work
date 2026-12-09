#include <bits/stdc++.h>
using namespace std;
using V=array<int,4>;
V v[81]; int plus_[81][81],neg_[81],q[81],bin[81][10];
vector<int> S,iso,cap{0},weights; int a=4;
int b[7]={5,5,5,11,11,11,11}, off[7]={0,9,36,0,1,27,28};
int F[7][10][3],R[7][81];
set<string> candidates[7]; long long total8[7]={};
int id(V x){int k=0;for(int t:x)k=3*k+t;return k;}
int norm(int x){return min(x,neg_[x]);}
int sum(int x,int y){return plus_[x][y];}
pair<int,int> canon(int d,int x){int k=81;for(int u:{0,a,neg_[a]})for(int z:{0,d,neg_[d]})k=min(k,sum(sum(x,u),z));return {norm(d),k};}
void orbits(){
 set<int> first;set<pair<int,int>> remain;
 vector<array<int,81>> fix;
 for(int d=1;d<81;d++)if(d==norm(d)&&q[d]==2)for(int x=0;x<81;x++)remain.insert(canon(d,x));
 int maps=0;
 for(int i:iso)for(int j:iso)for(int k:iso)for(int l:iso){int cols[]={i,j,k,l};array<int,81> f;bool seen[81]={};bool ok=true;for(int x=0;x<81;x++){int y=0;for(int t=0;t<4;t++)for(int h=0;h<v[x][t];h++)y=sum(y,cols[t]);if(seen[y]){ok=false;break;}seen[y]=true;f[x]=y;}if(!ok)continue;int mult=q[f[a]];if(!mult)continue;for(int x=0;x<81;x++)if(q[f[x]]!=mult*q[x]%3){ok=false;break;}if(!ok)continue;maps++;first.insert(norm(f[a]));if(norm(f[a])==a)fix.push_back(f);}
 assert(first.size()==30&&fix.size()==96&&maps==2880&&remain.size()==135);
 for(int r=0;r<7;r++){set<pair<int,int>> orbit;for(auto& f:fix)orbit.insert(canon(f[b[r]],f[off[r]]));for(auto p:orbit)assert(remain.erase(p)==1);cout<<"orbit "<<r<<" size "<<orbit.size()<<"\n";}assert(remain.empty());
}
void record(int M,int r,int shift){int B[10][3]={};string key(81,'0');for(int i=0;i<(int)cap.size();i++){int x=sum(cap[i],shift);key[x]='0'+weights[i];for(int s=0;s<10;s++)B[s][bin[x][s]]+=weights[i];}int T=0;for(int s=0;s<10;s++)T+=min({B[s][0]-F[r][s][0],B[s][1]-F[r][s][1],B[s][2]-F[r][s][2]});int h=11-3*M+T;if(h<0)return;assert(M==7&&h==0);candidates[r].insert(key);}
void weight_rec(int M,int r,int i,int left){if(i==(int)cap.size()){if(left)return;if(r>=0){record(M,r,0);return;}int B[10][3]={},T=0;for(int j=0;j<(int)cap.size();j++)for(int s=0;s<10;s++)B[s][bin[cap[j]][s]]+=weights[j];for(int s=0;s<10;s++)T+=min({B[s][0],B[s][1],B[s][2]});if(T<10)return;for(int t=0;t<81;t++)for(int z:{1,2,4,5,6})record(M,z,t);return;}
 for(int w=1;w<=3&&w<=left-(int)cap.size()+i+1;w++){bool ok=true;for(int j=0;j<i;j++){int lim=(r>=0&&j==0&&R[r][cap[i]])?5:4;if(w+weights[j]>lim)ok=false;}if(ok){weights[i]=w;weight_rec(M,r,i+1,left-w);}}}
void dfs(int start){int k=cap.size();if(k>=2){weights.resize(k);if(k<=7)weight_rec(7,-1,0,7);for(int r:{0,3})for(int M:{7,8})if(k<=M)weight_rec(M,r,0,M);}if(k==8)return;for(int x=start;x<81;x++){bool ok=true;for(int i=0;i<k;i++){if(!q[sum(x,neg_[cap[i]])])ok=false;for(int j=0;j<i;j++)if(sum(sum(x,cap[i]),cap[j])==0)ok=false;}if(ok){cap.push_back(x);dfs(x+1);cap.pop_back();}}}
int defect(const string& key,int r){int demand[111]={},available[111]={},B[10][3]={};for(int x=0;x<81;x++){int w=key[x]-'0';demand[x]=1+3*w-R[r][x];assert(demand[x]>=0);for(int s=0;s<10;s++)B[s][bin[x][s]]+=w;}for(int s=0;s<10;s++){int m=3;for(int j=0;j<3;j++)m=min(m,B[s][j]-F[r][s][j]);for(int j=0;j<3;j++)demand[81+3*s+j]=B[s][j]-F[r][s][j]-m;}
 for(int s=0;s<10;s++)for(int x=0;x<81;x++){int y=sum(x,S[s]),z=sum(y,S[s]),c=81+3*s+bin[x][s];if(x<y&&x<z&&demand[x]&&demand[y]&&demand[z]&&demand[c]){available[x]++;available[y]++;available[z]++;available[c]++;}}
 for(int x=0;x<111;x++)if(available[x]<demand[x])return x;return -1;}
int main(){for(int x=0;x<81;x++){int t=x;for(int i=3;i>=0;i--){v[x][i]=t%3;t/=3;}auto [i,j,k,l]=v[x];q[x]=(2*i*j+i*k+i*l+j*k+j*l+k*l)%3;V n=v[x];for(int& a:n)a=(3-a)%3;neg_[x]=id(n);if(x&&!q[x]){iso.push_back(x);if(x<neg_[x])S.push_back(x);}}assert(S.size()==10&&iso.size()==20);for(int x=0;x<81;x++)for(int y=0;y<81;y++){V z;for(int i=0;i<4;i++)z[i]=(v[x][i]+v[y][i])%3;plus_[x][y]=id(z);}for(int x=0;x<81;x++)for(int s=0;s<10;s++)bin[x][s]=(q[sum(x,S[s])]-q[x]+3)%3;
 orbits();for(int r=0;r<7;r++)for(auto [d,x]:{pair{a,0},pair{b[r],off[r]}}){for(int s=0;s<10;s++)if(bin[d][s]==0)F[r][s][bin[x][s]]++;for(int i=0;i<3;i++){R[r][x]++;x=sum(x,d);}}
 dfs(1);for(int r=0;r<7;r++){int point=0,quota=0;for(auto& c:candidates[r]){int d=defect(c,r);assert(d>=0);if(d<81)point++;else quota++;}cout<<"case "<<r<<" M7 "<<candidates[r].size()<<" point "<<point<<" quota "<<quota<<"\n";}
}
