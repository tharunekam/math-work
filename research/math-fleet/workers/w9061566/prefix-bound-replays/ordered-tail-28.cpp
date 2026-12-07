#include <algorithm>
#include <iostream>
#include <vector>
#include <array>
#include <cstring>
using namespace std;
int N=328,T[330],J=0,D, U[]={0,1,3,5,9,13,17,21,27,33,41,47,55,65,73,81,93,105,117,129,141,153,165,181,197,213,301,328};
int S[28],seen[800], pr[400], ex[400],dp[2][400];
short F[400][28][400];
long long nodes[30],good[30];
int bounds(int j,int t){
 int m=27-j;
 if(!m)return 1000;
 int x=S[j+1];
 int fixed=0;
 for(int v=t;v<=N;v++){if(seen[v])fixed++;}
 for(int v=0;v<=min(U[j],x-1);v++){int n=0;for(int h=j+1;h<28;h++){int w=v+S[h];if(w>=t&&w<=N&&!seen[w])n++;} ex[v]=n;}
 dp[0][0]=ex[0]+F[t][0][0];
 for(int i=1;i<=j;i++){
  int hi=min(U[i],x-(j+1-i)),lastHi=min(U[i-1],x-(j+2-i)), best=-10000;
  int *a=dp[(i-1)%2],*b=dp[i%2];
  for(int v=i;v<=hi;v++){if(v-1<=lastHi)best=max(best,a[v-1]);b[v]=best+F[t][i][v]+ex[v]-(2*v>=t&&2*v<=N&&seen[2*v]);}
 }
 int best=*max_element(dp[j%2]+j,dp[j%2]+min(U[j],x-1)+1);
 return fixed+best-(N-t+1);
}
bool viable(int j){for(int i=0;i<J;i++)if(bounds(j,T[i])<0)return false;return true;}
void loop(int j){
 nodes[j]++;
 if(j<27&&!viable(j))return;
 good[j]++;
 if(27-j>=D)return;
 for(int v=j;v<=min(U[j],j==27?N:S[j+1]-1);v++){
  S[j]=v;for(int h=j;h<28;h++)seen[v+S[h]]++;loop(j-1);for(int h=j;h<28;h++)seen[v+S[h]]--;
 }
}
int main(int argc,char**argv){N=atoi(argv[1]);D=atoi(argv[2]);int mode=atoi(argv[3]);U[27]=N;
 vector<int> ts={223,211,229,205,239,199,251,187,175,259,163,271,151,283,139,295,127,307,109,319,97,79,61,43,25};
 if(mode>0)for(int t=1;t<=N;t+=mode)ts.push_back(t);
 for(int t:ts){if(t>N||find(T,T+J,t)!=T+J)continue;T[J++]=t;for(int j=0;j<=27;j++)for(int v=j;v<=min(N,U[j]);v++){int z=(t<=2*v&&2*v<=N);for(int i=0;i<j;i++)if(max(i,t-v)<=min({U[i],v-(j-i),N-v}))z++;F[t][j][v]=z;}}
 loop(27);for(int j=27;j>=27-D;j--)cout<<27-j<<" "<<nodes[j]<<" "<<good[j]<<endl;
}
