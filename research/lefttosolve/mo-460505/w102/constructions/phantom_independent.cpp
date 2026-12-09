#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using V=array<int,4>;
V v[81]; int id(V x){return ((x[0]*3+x[1])*3+x[2])*3+x[3];} // big endian, independent of first replay
V plusv(V a,V b){for(int i=0;i<4;i++)a[i]=(a[i]+b[i])%3;return a;}
V minusv(V a){for(auto &x:a)x=(3-x)%3;return a;}
int dot(V a,V b){int s=0;for(int i=0;i<4;i++)s+=a[i]*b[i];return s%3;}
int sumid(int a,int b){return id(plusv(v[a],v[b]));}
int negid(int a){return id(minusv(v[a]));}
vector<int> S,A,cap{0};bool sh[81];vector<int> weights;map<int,long long> hist;
set<vector<int>> normalized;vector<vector<int>> allRows;vector<vector<int>> columns(112);array<int,112> demand;vector<bool> live;long long nodes=0;
void chooseRow(int r,vector<int>& removed){assert(live[r]);live[r]=false;removed.push_back(r);for(int c:allRows[r]){assert(demand[c]>0);if(--demand[c]==0)for(int j:columns[c])if(live[j]){live[j]=false;removed.push_back(j);}}}
void undo(int r,const vector<int>& removed){for(int c:allRows[r])demand[c]++;for(int j:removed)live[j]=true;}
bool solve();
bool combinations(const vector<int>& opts,int at,int n){if(n==0)return solve();for(int i=at;i<=(int)opts.size()-n;i++){int r=opts[i];if(!live[r])continue;vector<int> removed;chooseRow(r,removed);bool ok=combinations(opts,i+1,n-1);undo(r,removed);if(ok)return true;}return false;}
bool solve(){++nodes;int c=-1;vector<int> opts;double score=1e9;for(int j=0;j<112;j++)if(demand[j]){vector<int> cur;for(int r:columns[j])if(live[r])cur.push_back(r);if((int)cur.size()<demand[j])return false;double z=(double)cur.size()/demand[j];if(z<score){c=j;score=z;opts=move(cur);}}if(c<0)return true;return combinations(opts,0,demand[c]);}
void build_rows(){for(int s=0;s<10;s++)for(int x=0;x<81;x++){int y=sumid(x,S[s]),z=sumid(y,S[s]);if(x<y&&x<z)allRows.push_back({x,y,z,81+3*s+dot(v[A[s]],v[x])});}
for(int i=0;i<10;i++)for(int j=0;j<i;j++){set<int> D;for(int a:{0,S[i],negid(S[i])})for(int b:{0,S[j],negid(S[j])})D.insert(sumid(a,b));assert(D.size()==9);for(int x=0;x<81;x++){vector<int> r;for(int y:D)r.push_back(sumid(x,y));if(x!=*min_element(r.begin(),r.end()))continue;r.push_back(111);allRows.push_back(r);}}
assert(allRows.size()==675);for(int i=0;i<(int)allRows.size();i++)for(int c:allRows[i])columns[c].push_back(i);}
void test_weight(int i,int rem,int maxw){if(i==(int)cap.size()){if(rem)return;int B[10][3]={};for(int j=0;j<10;j++)for(int k=0;k<(int)cap.size();k++)B[j][dot(v[A[j]],v[cap[k]])]+=weights[k];int T=0;for(auto& b:B)T+=*min_element(b,b+3);if(T<9)return;assert(T==9);hist[cap.size()]++;assert(cap.size()==6); // any surviving h=1 M=6 configuration is unweighted
// translate every fixed-zero support by every vector, retaining only compatible copies with the fixed physical line (0,4,8)
for(int x=0;x<81;x++){bool ok=true;for(int j=0;j<10;j++)if(dot(v[A[j]],v[4])==0){int b=dot(v[A[j]],v[negid(x)]);if(B[j][b]==*min_element(B[j],B[j]+3))ok=false;}if(ok){vector<int> q;for(int y:cap)q.push_back(sumid(x,y));sort(q.begin(),q.end());normalized.insert(q);}}
return;}for(int w=1;w<=min({3,4-maxw,rem-(int)cap.size()+i+1});w++){weights[i]=w;test_weight(i+1,rem-w,max(w,maxw));}}
void dfs(int start){if(cap.size()>=3){weights.resize(cap.size());test_weight(0,6,0);}if(cap.size()==6)return;for(int x=start;x<81;x++){bool ok=true;for(int i=0;i<(int)cap.size();i++){if(sh[sumid(x,negid(cap[i]))])ok=false;for(int j=0;j<i;j++)if(sumid(sumid(cap[i],cap[j]),x)==0)ok=false;}if(ok){cap.push_back(x);dfs(x+1);cap.pop_back();}}}
int main(){for(int x=0;x<81;x++){int a=x;for(int i=3;i>=0;i--){v[x][i]=a%3;a/=3;}}for(string s:{"1000","0100","0010","0001","0111","1011","1102","1120","1212","1221"}){V x;for(int i=0;i<4;i++)x[i]=s[i]-'0';int k=id(x);S.push_back(k);sh[k]=sh[negid(k)]=true;}for(int s:S){int n=0;for(int a=1;a<81;a++)if(a<negid(a)&&dot(v[s],v[a])==0){int k=0;for(int t:S)k+=dot(v[t],v[a])==0;if(k==1){A.push_back(a);n++;}}assert(n==1);}dfs(1);build_rows();int excluded=0,feasible=0;map<int,int> hit;
for(auto q:normalized){bool p[81]={};for(int x:q)p[x]=true;int B[10][3]={};for(int j=0;j<10;j++){for(int x:q)B[j][dot(v[A[j]],v[x])]++;if(dot(v[A[j]],v[4])==0)B[j][0]--;for(int b=0;b<3;b++)demand[81+3*j+b]=B[j][b]-*min_element(B[j],B[j]+3);}for(int x=0;x<81;x++)demand[x]=1+3*p[x]-(x==0||x==4||x==8);demand[111]=1;hit[p[0]+p[4]+p[8]]++;live.assign(allRows.size(),true);for(int r=0;r<(int)allRows.size();r++){int k=0;for(int c:allRows[r])if(demand[c]==0)live[r]=false;else if(c<81&&p[c])k++;if(allRows[r].size()==10&&k>2)live[r]=false;}if(solve())feasible++;else excluded++;}
for(auto[k,n]:hist)cout<<"support "<<k<<" "<<n<<"\n";for(auto[k,n]:hit)cout<<"hits "<<k<<" "<<n<<"\n";cout<<"fixed-line "<<normalized.size()<<" excluded "<<excluded<<" feasible "<<feasible<<" nodes "<<nodes<<endl;}
