#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
int main(){
 const int Q=9699690,W=30000,A=1321;
 vector<int> residues;for(int i=0;i<Q;i++)if(gcd(i,Q)==1)residues.push_back(i);
 int n=residues.size();assert(n==1658880);
 for(int i=0;i<n;i++)residues.push_back(residues[i]+Q);
 map<int,pair<int,int>> cache;
 auto range=[&](int w){if(cache.count(w))return cache[w];assert(w>0 && w<Q);int lo=n,hi=0,j=0,k=0;for(int i=0;i<n;i++){while(residues[j]<residues[i]+w)j++;while(residues[k]<=residues[i]+w)k++;hi=max(hi,j-i);lo=min(lo,k-i-1);}return cache[w]={lo,hi};};
 vector<int> primes;for(int p=2;p<A;p++){bool prime=true;for(int d=2;d*d<=p;d++)if(p%d==0){prime=false;break;}if(prime)primes.push_back(p);}
 int bad=0,num=0;for(int p:primes)if(p>19){bad+=range((W+p-1)/p).second;num++;}
 auto [lo,hi]=range(W);
 cout<<"Q="<<Q<<" phi="<<n<<" width="<<W<<" limit="<<A<<" medium="<<num<<" min="<<lo<<" max="<<hi<<" bad="<<bad<<" slack="<<lo-bad<<"\n";
 assert(lo==5119 && hi==5142 && bad==5086);
 cout<<"cutoff="<<17LL*A*A*W<<"\n";
}
