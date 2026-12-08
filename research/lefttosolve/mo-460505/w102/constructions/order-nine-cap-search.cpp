#include <cstdio>
#include <algorithm>
#include <vector>
using namespace std;
using U=__uint128_t;
U ban[81],tri[81][81];int best=0,target=12;long long nodes=0;vector<int> S;
int pop(U x){return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64));}
int first(U x){return (unsigned long long)x?__builtin_ctzll((unsigned long long)x):64+__builtin_ctzll((unsigned long long)(x>>64));}
bool rec(U A){++nodes;if((int)S.size()>best){best=S.size();fprintf(stderr,"best %d nodes %lld\n",best,nodes);if(best>=target){for(int i:S)printf("%d ",i);puts("");return true;}}
 while(A){if(S.size()+pop(A)<target)return false;int i=first(A);A^=U(1)<<i;U B=A&~ban[i];for(int j:S)B&=~tri[i][j];S.push_back(i);if(rec(B))return true;S.pop_back();}return false;}
int main(int argc,char**argv){if(argc>1)target=atoi(argv[1]);int b,t;scanf("%d%d",&b,&t);for(int l=0;l<b;l++){int i,j;scanf("%d%d",&i,&j);ban[i]|=U(1)<<j;ban[j]|=U(1)<<i;}for(int l=0;l<t;l++){int i,j,k;scanf("%d%d%d",&i,&j,&k);tri[i][j]|=U(1)<<k;tri[j][i]|=U(1)<<k;tri[i][k]|=U(1)<<j;tri[k][i]|=U(1)<<j;tri[j][k]|=U(1)<<i;tri[k][j]|=U(1)<<i;}bool ok=rec((U(1)<<81)-1);printf("target %d exists %d nodes %lld best_seen %d\n",target,ok,nodes,best);}
