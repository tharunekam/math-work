#include <array>
#include <iostream>
#include <numeric>
#include <cstdint>
#include <algorithm>
using namespace std;
array<int,13> a;
array<uint64_t,17> bymax{}, prime{}, primitive{}, bounds{};
uint64_t total=0, noprime=0, nonprimitive=0, bad=0;
int h(int d){if(d==2||d==4)return 5;if(d==3)return 8;if(d<=8)return 11;return 12;}
void visit(){++total; int mx=a.back();if(none_of(a.begin(),a.end(),[](int x){return x==5||x==7||x==11||x==13;})){++noprime;return;} ++prime[mx];int g=0;for(int x:a)g=gcd(g,x);if(g!=1){++nonprimitive;return;}++primitive[mx]; for(int d=2;d<=16;++d){int k=count_if(a.begin(),a.end(),[&](int x){return x%d==0;});if(k>13-h(d)){++bad;return;}}++bounds[mx];}
void rec(int i,int lo){if(i==13){visit();return;}for(int x=lo;x<=16;++x){a[i]=x;rec(i+1,x);}}
int main(){rec(0,2);cout<<"total "<<total<<" no_prime "<<noprime<<" nonprimitive "<<nonprimitive<<" bad_support "<<bad<<'\n';for(int m=2;m<=16;++m)cout<<m<<' '<<prime[m]<<' '<<primitive[m]<<' '<<bounds[m]<<'\n';}
