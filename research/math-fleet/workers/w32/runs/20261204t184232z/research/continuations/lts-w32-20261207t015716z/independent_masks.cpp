#include <bits/stdc++.h>
using namespace std; using U=uint64_t;
#ifndef W
#define W 7
#endif
constexpr int M=W*W, R=1024; constexpr U ALL=(1ULL<<M)-1;
int tx,ty,n,scope,req,best=INT_MAX; long long graphs=0,nodes=0,complete=0,primitive=0;
array<U,M> adj; array<int,2*M> selected;
vector<int> spf(2*(R+W)*(R+W)+1); vector<unsigned char> flags(spf.size());
int dist(int a,int b){int ax=a%W,ay=a/W,bx=tx+b%W,by=ty+b/W;return ax*ax+ay*ay+bx*bx+by*by-2*(ax*bx+ay*by);}
void check(U A,int depth){if(depth==n){++complete;int g=0;set<int> d;for(int i=0;i<n;i++){int b=selected[i]; for(int j=n;j<2*n;j++){int a=selected[j];int v=dist(a,b);assert(v>0&&flags[v]==req);d.insert(v);g=gcd(g,v);}}if(g==1){++primitive;best=min(best,(int)d.size());}return;}while(__builtin_popcountll(A)>=n-depth){int a=63-__builtin_clzll(A);A^=1ULL<<a;selected[n+depth]=a;check(A,depth+1);}}
// B-first search. Opposite orientation and ordering; filter remaining B vertices against the new common neighborhood.
void search(U B,U A,int depth){++nodes;if(depth==n){check(A,0);return;}while(__builtin_popcountll(B)>=n-depth){int b=63-__builtin_clzll(B);B^=1ULL<<b;U a=A&adj[b];if(__builtin_popcountll(a)<n)continue;U next=B;for(U c=B;c;c&=c-1){int j=63-__builtin_clzll(c);if(__builtin_popcountll(a&adj[j])<n)next^=1ULL<<j;}if(__builtin_popcountll(next)<n-depth-1)continue;selected[depth]=b;search(next,a,depth+1);}}
int main(int argc,char**argv){n=atoi(argv[1]);int lim=atoi(argv[2]);scope=atoi(argv[3]);req=scope==3?7:3;
 // Smallest-prime-factor recurrence, independently of the original marking sieve.
 for(int p=2;p<(int)spf.size();p++)if(!spf[p]){spf[p]=p;if((long long)p*p<(int)spf.size())for(long long q=(long long)p*p;q<(int)spf.size();q+=p)if(!spf[q])spf[q]=p;}
 for(int v=2;v<(int)spf.size();v++){int p=spf[v],bit=0;if(p%4==1){if(p<=53)bit=1;else if(p>=101&&p<=(scope==2?4093:397))bit=2;else if(scope==3&&p>=1009&&p<=4093)bit=4;}flags[v]=flags[v/p]|bit;}
 for(tx=W;tx<=lim;tx++)for(ty=0;ty<=tx;ty++){++graphs;U B=0;for(int b=0;b<M;b++){U row=0;for(int a=0;a<M;a++)if(flags[dist(a,b)]==req)row|=1ULL<<a;adj[b]=row;if(__builtin_popcountll(row)>=n)B|=1ULL<<b;}if(__builtin_popcountll(B)>=n)search(B,ALL,0);}
 cout<<"{\"W\":"<<W<<",\"graphs\":"<<graphs<<",\"nodes\":"<<nodes<<",\"cliques\":"<<complete<<",\"primitive\":"<<primitive<<",\"target\":"<<n<<",\"lim\":"<<lim<<",\"scope\":"<<scope<<",\"bestK\":"<<(best==INT_MAX?-1:best)<<"}\n";
}
