#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Bits=bitset<700>;
int add[81][81],neg[81],dot[81][81];
vector<int>S{1,3,9,27,39,37,58,22,70,52}; // overwritten by physical strings below
vector<int>A,rep; bool sh[81];
int enc(string s){int x=0,f=1;for(char c:s){x+=(c-'0')*f;f*=3;}return x;}
int canon(int x){return min(x,neg[x]);}
vector<vector<int>> rows;array<Bits,112> cols;int ps[6],total=0;uint64_t nodes=0,limit=1000000; bool aborted=false; int solved=0,excluded=0,deferred=0;map<int,int> hits;
bool search(Bits active,array<int,112> need){if(++nodes>limit){aborted=true;return false;}int c=-1;double best=1e9;for(int j=0;j<112;j++)if(need[j]){int n=(active&cols[j]).count();if(n<need[j])return false;double score=(double)n/need[j];if(score<best){best=score;c=j;}}if(c<0)return true;Bits choices=active&cols[c];int n=choices.count();int r=-1;for(int i=0;i<(int)rows.size();i++)if(choices[i]){r=i;break;}assert(r>=0);auto more=need;Bits next=active;next.reset(r);for(int j:rows[r]){if(--more[j]==0)next&=~cols[j];}if(search(next,more))return true;if(aborted)return false;if(n==need[c])return false;active.reset(r);return search(active,need);}
void test(){int B[10][3]={};bool p[81]={};for(int x:ps){p[x]=true;for(int j=0;j<10;j++)B[j][dot[A[j]][x]]++;}int T=0;for(auto& b:B)T+=*min_element(b,b+3);if(T!=9)return;int d=4;for(int j=0;j<10;j++)if(dot[A[j]][d]==0){if(B[j][0]==*min_element(B[j],B[j]+3))return;B[j][0]--;}
++total;hits[p[4]+p[8]+1]++;array<int,112> need{};for(int x=0;x<81;x++)need[x]=1+3*p[x]-(x==0||x==4||x==8);for(int j=0;j<10;j++)for(int b=0;b<3;b++)need[81+3*j+b]=B[j][b]-*min_element(B[j],B[j]+3);need[111]=1;rows.clear();for(auto&c:cols)c.reset();auto addrow=[&](vector<int> r){for(int j:r)if(!need[j])return;int k=rows.size();assert(k<700);rows.push_back(r);for(int j:r)cols[j].set(k);};
for(int i=0;i<10;i++)for(int x=0;x<81;x++){int y=add[x][S[i]],z=add[y][S[i]];if(x<y&&x<z)addrow({x,y,z,81+3*i+dot[A[i]][x]});}
for(int i=0;i<10;i++)for(int j=0;j<i;j++){int a=S[i],b=S[j];vector<int>D{0,a,neg[a],b,neg[b],add[a][b],add[a][neg[b]],add[neg[a]][b],add[neg[a]][neg[b]]};for(int x=0;x<81;x++){vector<int> r;int shorts=0;for(int y:D){int z=add[x][y];r.push_back(z);shorts+=p[z];}if(x!=*min_element(r.begin(),r.end())||shorts>2)continue;r.push_back(111);addrow(r);}}
Bits active;for(int i=0;i<(int)rows.size();i++)active.set(i);nodes=0;aborted=false;bool ok=search(active,need);if(ok)solved++;else if(aborted)deferred++;else excluded++;if(total<=10||total%10==0)cerr<<total<<" "<<solved<<" "<<excluded<<" "<<deferred<<" nodes "<<nodes<<endl;
}
void dfs(int k,int start){if(k==6){test();return;}for(int x=start;x<81;x++){bool ok=true;for(int i=0;i<k;i++){if(sh[add[x][neg[ps[i]]]])ok=false;for(int j=0;j<i;j++)if(add[add[ps[i]][ps[j]]][x]==0)ok=false;}if(ok){ps[k]=x;dfs(k+1,x+1);}}}
int main(){for(int x=0;x<81;x++)for(int y=0;y<81;y++){int a=x,b=y,f=1,z=0,t=0;for(int i=0;i<4;i++){z+=((a%3+b%3)%3)*f;t+=(a%3)*(b%3);a/=3;b/=3;f*=3;}add[x][y]=z;dot[x][y]=t%3;if(!z)neg[x]=y;}S.clear();for(string s:{"1000","0100","0010","0001","0111","1011","1102","1120","1212","1221"}){int x=enc(s);S.push_back(x);sh[x]=sh[neg[x]]=true;}for(int x=1;x<81;x++)if(x<neg[x])rep.push_back(x);for(int s:S){int count=0;for(int a:rep)if(dot[a][s]==0){int n=0;for(int t:S)n+=dot[a][t]==0;if(n==1){A.push_back(a);count++;}}assert(count==1);}ps[0]=0;dfs(1,1);cout<<"total "<<total<<" feasible "<<solved<<" excluded "<<excluded<<" deferred "<<deferred<<endl;for(auto [k,v]:hits)cout<<"hits "<<k<<" "<<v<<endl;}
