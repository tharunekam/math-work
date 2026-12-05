#include <iostream>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#include <cassert>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std; using U=__uint128_t; using W=boost::multiprecision::uint256_t;
U pow10[30]; W P[60]; uint64_t states[30], tests, hits; int k, hmax, h; U lo[12],hi[12];
string st(U n){if(!n)return "0";string s;while(n){s+=char('0'+n%10);n/=10;}reverse(s.begin(),s.end());return s;}
W T(U n){return W(n)*(W(n)+1)/2;}
U minidx(W m){U a=0,b=1;while(T(b)<m)b*=2;while(a<b){U c=a+(b-a)/2;if(T(c)<m)a=c+1;else b=c;}return a;}
void check(U n,int h){++tests;string s=T(n).convert_to<string>();if((int)s.size()!=2*k+1+h)return;for(int i=1;i<(int)s.size();i++){int d=i<=h?0:i<=h+k?2:1;if(abs(s[i]-s[i-1])!=d)return;}++hits;cout<<"hit k="<<k<<" h="<<h<<" n="<<st(n)<<" m="<<s<<"\n";}
// n represents one index residue modulo 2*10^j; d is its highest known low digit.
// For each h, stop as soon as 2*10^j exceeds the complete index interval width.
void dfs(U n,int j,int d,int h0){++states[j];U mod=2*pow10[j];for(;h0<=hmax && mod>hi[h0]-lo[h0];++h0){U x=n;if(x<lo[h0])x+=((lo[h0]-x+mod-1)/mod)*mod;if(x<=hi[h0])check(x,h0);}if(h0>hmax)return;
 int step=j<=k?1:j<=2*k?2:0; // next digit at position j, counted from units
 int base=(T(n)/P[j]%10).convert_to<int>();int slope=(2*(n%5)+1)%10;
 for(int t=0;t<10;t++){int nd=(base+slope*t)%10;if(abs(nd-d)==step)dfs(n+mod*t,j+1,nd,h0);}
}
int main(int argc,char**argv){int start=stoi(argv[1]),end=stoi(argv[2]);hmax=stoi(argv[3]);assert(end<=23&&hmax<=8);pow10[0]=1;P[0]=1;for(int i=1;i<30;i++)pow10[i]=pow10[i-1]*10;for(int i=1;i<60;i++)P[i]=P[i-1]*10;
for(k=start;k<=end;k++){fill(std::begin(states),std::end(states),0);tests=hits=0;for(h=0;h<=hmax;h++){lo[h]=minidx(P[2*k+h]);hi[h]=minidx(P[2*k+h+1])-1;}for(U n=0;n<20;n++)dfs(n,1,(T(n)%10).convert_to<int>(),0);cout<<"k="<<k<<" h=0.."<<hmax<<" tested="<<tests<<" hits="<<hits<<" states=";for(int j=1;j<30&&states[j];j++)cout<<j<<":"<<states[j]<<",";cout<<endl;}}
