#include <bits/stdc++.h>
using namespace std;
int add(int x,int y,int k=1){int z=0;for(int p=1;p<81;p*=3,x/=3,y/=3)z+=((x%3+k*(y%3)+3)%3)*p;return z;}
int dot(int x,int y){int r=0;for(int i=0;i<4;i++,x/=3,y/=3)r+=(x%3)*(y%3);return r%3;}
int norm(int x){return min(x,add(0,x,2));}
vector<int> O={1,3,9,27,39,37,58,22,70,52}; // replaced below by direct tuple encoding
int enc(int a,int b,int c,int d){return a+3*b+9*c+27*d;}
bool S[81],allowed[81][81];int sum3[81][81],bin[10][81];
vector<int> chosen;long long supports[11],hist[11][31];
void score(int i,int j){int k=chosen.size(),T=0;for(int t=0;t<10;t++){int m[3]={};for(int x:chosen)m[bin[t][x]]++;if(i>=0)m[bin[t][chosen[i]]]++;if(j>=0)m[bin[t][chosen[j]]]++;T+=min({m[0],m[1],m[2]});}hist[k][T]++;}
void go(vector<int> avail){int k=chosen.size();if(k>=8){supports[k]++;if(k==10){score(-1,-1);return;}if(k==9)for(int i=0;i<k;i++)score(i,-1);if(k==8)for(int i=0;i<k;i++)for(int j=i;j<k;j++)score(i,j);}if(k+avail.size()<8)return;for(int i=0;i<(int)avail.size();i++){int x=avail[i];vector<int> next;for(int j=i+1;j<(int)avail.size();j++){int y=avail[j];if(!allowed[x][y])continue;bool ok=true;for(int a:chosen)if(sum3[a][x]==y){ok=false;break;}if(ok)next.push_back(y);}chosen.push_back(x);go(next);chosen.pop_back();}}
int main(){O={enc(1,0,0,0),enc(0,1,0,0),enc(0,0,1,0),enc(0,0,0,1),enc(0,1,1,1),enc(1,0,1,1),enc(1,1,0,2),enc(1,1,2,0),enc(1,2,1,2),enc(1,2,2,1)};for(int x:O)S[norm(x)]=true;int n=0;for(int x=1;x<81;x++)if(norm(x)==x){int k=0;for(int a:O)k+=dot(x,a)==0;if(k==1){for(int y=0;y<81;y++)bin[n][y]=dot(x,y);n++;}}assert(n==10);for(int x=0;x<81;x++)for(int y=0;y<81;y++){allowed[x][y]=x!=y&&!S[norm(add(x,y,2))];sum3[x][y]=add(0,add(x,y),2);}int v=enc(0,0,1,1);assert(allowed[0][v]);chosen={0,v};vector<int> avail;for(int y=1;y<81;y++)if(allowed[0][y]&&allowed[v][y]&&y!=sum3[0][v])avail.push_back(y);go(avail);for(int k=8;k<=10;k++){cout<<k<<" support "<<supports[k]<<" hist";for(int t=0;t<=30;t++)if(hist[k][t])cout<<" "<<t<<":"<<hist[k][t];cout<<"\n";}}
