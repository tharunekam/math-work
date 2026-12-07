#include <iostream>
#include <vector>
#include <cassert>
using namespace std;
int main(){int L,K,parity;while(cin>>L>>K>>parity){vector<int> P(K),R(K);vector<long long>E(K),C(K,0);vector<vector<int>>F(K,vector<int>(L+2));for(int k=0;k<K;++k){cin>>P[k]>>R[k]>>E[k];int p=P[k];assert(p>2&&R[k]>=0&&R[k]<p);for(int d=2;d*d<=p;++d)assert(p%d);F[k][1]=1;for(int i=2;i<L+2;++i)F[k][i]=(F[k][i-1]+F[k][i-2])%p;assert(F[k][L]==0&&F[k][L+1]==1);}
long long total=0;for(int i=0;i<L;++i)for(int j=0;j<L;++j){bool a=i%3,b=j%3;if(parity?!(a&&b):a==b)continue;++total;for(int k=0;k<K;++k){long long s=F[k][i]+1LL*F[k][j]*F[k][j];if(s%P[k]==R[k])break;++C[k];}}
assert(total==4LL*L*L/9);for(int k=0;k<K;++k)assert(C[k]==E[k]);cout<<"PASS "<<parity<<" pairs "<<total<<" surviving "<<C.back()<<" verified prefixes "<<K<<endl;}}
