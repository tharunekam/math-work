#include <bits/stdc++.h>
using namespace std; using U=uint64_t;
#ifndef W
#define W 7
#endif
constexpr int M=W*W, R=1024; constexpr U ALL=(1ULL<<M)-1;
int gx,gy,req; long long graphs=0,nodes=0,cliques=0,primitive=0;
int bestK=INT_MAX; vector<unsigned char> cover(2*(R+W)*(R+W)+1);
array<U,M> adj; vector<int> chosen;
int d2(int a,int b){int dx=gx+b%W-a%W,dy=gy+b/W-a/W; return dx*dx+dy*dy;}
void eval(U B,int n){
  ++cliques; int g=0; vector<int> ds,bs; for(U m=B;m;m&=m-1){int b=__builtin_ctzll(m); bs.push_back(b);for(int a:chosen){int d=d2(a,b);if(cover[d]!=req||d==0)abort();g=gcd(g,d);ds.push_back(d);}}
  if(g!=1)return; ++primitive;sort(ds.begin(),ds.end());int K=unique(ds.begin(),ds.end())-ds.begin();
  if(K<bestK){bestK=K;cout<<"{\"n\":"<<n<<",\"K\":"<<K<<",\"T\":["<<gx<<","<<gy<<"],\"A\":[";for(int j=0;j<n;j++){if(j)cout<<",";cout<<chosen[j];}cout<<"],\"B\":[";for(int j=0;j<n;j++){if(j)cout<<",";cout<<bs[j];}cout<<"]}\n";}
}
void subsets(U B,U C,int left,int n){if(!left){eval(B,n);return;}while(__builtin_popcountll(C)>=left){U t=C&-C; C-=t;subsets(B|t,C,left-1,n);}}
void dfs(U A,U B,int n){++nodes;int left=n-chosen.size();if(!left){subsets(0,B,n,n);return;}while(__builtin_popcountll(A)>=left){int a=__builtin_ctzll(A);A&=A-1;U b=B&adj[a];if(__builtin_popcountll(b)<n)continue;U next=A;for(U m=A;m;m&=m-1){int x=__builtin_ctzll(m);if(__builtin_popcountll(b&adj[x])<n)next&=~(1ULL<<x);}if(__builtin_popcountll(next)<left-1)continue;chosen.push_back(a);dfs(next,b,n);chosen.pop_back();}}
int main(int argc,char**argv){int target=atoi(argv[1]), lim=atoi(argv[2]), scope=atoi(argv[3]); req=scope==3?7:3;
 vector<bool> isprime(4094,true);isprime[0]=isprime[1]=false;for(int p=2;p*p<=4093;p++)if(isprime[p])for(int q=p*p;q<=4093;q+=p)isprime[q]=false;
 for(int p=5;p<=4093;p+=4)if(isprime[p]){int bit=p<=53?1:p>=101&&p<=(scope==2?4093:397)?2:scope==3&&p>=1009?4:0;if(bit)for(int q=p;q<(int)cover.size();q+=p)cover[q]|=bit;}
 for(gx=W;gx<=lim;gx++)for(gy=0;gy<=gx;gy++){++graphs;U A=0;for(int a=0;a<M;a++){U row=0;for(int b=0;b<M;b++)if(cover[d2(a,b)]==req)row|=1ULL<<b;adj[a]=row;if(__builtin_popcountll(row)>=target)A|=1ULL<<a;}if(__builtin_popcountll(A)<target)continue;dfs(A,ALL,target);}
 cout<<"{\"W\":"<<W<<",\"graphs\":"<<graphs<<",\"nodes\":"<<nodes<<",\"cliques\":"<<cliques<<",\"primitive\":"<<primitive<<",\"target\":"<<target<<",\"lim\":"<<lim<<",\"scope\":"<<scope<<",\"bestK\":"<<(bestK==INT_MAX?-1:bestK)<<"}\n";
}
