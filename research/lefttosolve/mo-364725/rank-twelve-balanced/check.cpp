#include <array>
#include <algorithm>
#include <numeric>
#include <iostream>
#include <cstdint>
using namespace std;
array<int,13>a; array<int,17> m{}; array<int,15> vals{}, counts{}, z{};
constexpr int ps[]={2,3,5,7,11};
struct Basis{int p=0,k=0,r=0; int b[15][15]{}; bool needed=false;
 void add(){int v[15];for(int i=0;i<k;++i)v[i]=(z[i]%p+p)%p;for(int i=0;i<k;++i){if(!v[i])continue;if(b[i][i]){int c=v[i];for(int j=i;j<k;++j)v[j]=(v[j]-c*b[i][j]%p+p)%p;}else{int inv=1;while(inv*v[i]%p!=1)++inv;for(int j=i;j<k;++j)b[i][j]=v[j]*inv%p;++r;return;}}}
};
array<Basis,5> bs; int k; int tail[16]; uint64_t total=0,profiles=0,fail=0,low=0,high=0,lowfail=0,highfail=0;array<uint64_t,17> bad{},good{};array<uint64_t,5> failp{};
bool done(){for(auto &b:bs)if(b.needed&&b.r<k-1)return false;return true;}
void rows(int i,int s){if(done())return;if(i==k-1){if(s%vals[i])return;int x=-s/vals[i];if(abs(x)>counts[i])return;z[i]=x;for(auto &b:bs)if(b.needed&&b.r<k-1)b.add();return;}
for(int x=-counts[i];x<=counts[i];++x){int t=s+x*vals[i];if(abs(t)>tail[i+1])continue;z[i]=x;rows(i+1,t);if(done())return;}}
int h(int d){if(d==2||d==4)return 5;if(d==3)return 8;if(d<=8)return 11;return 12;}
void visit(){++total;int mx=a.back();if(!(m[5]||m[7]||m[11]||m[13]))return;int g=0;for(int v:a)g=gcd(g,v);if(g!=1)return;for(int d=2;d<=16;++d){int c=0;for(int j=d;j<=16;j+=d)c+=m[j];if(c>13-h(d))return;}++profiles;if(mx<=8)++low;else ++high;k=0;for(int v=2;v<=16;++v)if(m[v]){vals[k]=v;counts[k++]=m[v];}tail[k]=0;for(int i=k-1;i>=0;--i)tail[i]=tail[i+1]+vals[i]*counts[i];for(int i=0;i<5;++i){bs[i]=Basis{};bs[i].p=ps[i];bs[i].k=k;bs[i].needed=ps[i]>16/mx;}rows(0,0);if(!done()){++fail;++bad[mx];if(mx<=8)++lowfail;else ++highfail;for(int i=0;i<5;++i)if(bs[i].needed&&bs[i].r<k-1)++failp[i];}else ++good[mx];}
void rec(int i,int lo){if(i==13){visit();return;}for(int v=lo;v<=16;++v){a[i]=v;++m[v];rec(i+1,v);--m[v];}}
int main(){rec(0,2);cout<<"total "<<total<<" profiles "<<profiles<<" rejected "<<fail<<"\n";cout<<"low "<<low<<" rejected "<<lowfail<<" high "<<high<<" rejected "<<highfail<<"\n";for(int i=0;i<5;++i)cout<<"p "<<ps[i]<<" rejected "<<failp[i]<<"\n";for(int i=2;i<=16;++i)cout<<"max "<<i<<" rejected "<<bad[i]<<" surviving "<<good[i]<<"\n";}
