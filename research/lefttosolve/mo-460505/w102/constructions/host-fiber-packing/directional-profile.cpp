// Exact grouped-direction profiles, same physical cap generator as verify-cap-line-multiplicity.cpp.
#include <array>
#include <vector>
#include <cstdint>
#include <cassert>
#include <iostream>
#include <fstream>
#include <algorithm>
using namespace std;using V=array<int,3>;using B=uint32_t;
int mod(int x){return (x%3+3)%3;}int code(V v){return 9*v[0]+3*v[1]+v[2];}V dec(int n){return {n/9,n/3%3,n%3};}B bit(int i){return 1u<<i;}int pop(B &x){int i=__builtin_ctz(x);x&=x-1;return i;}int cnt(B x){return __builtin_popcount(x);}
V D[4]={{1,0,0},{0,1,0},{0,0,1},{1,1,1}};B lines[36],pairconf[27],third[27][27];vector<B> caps;
void gen(B c,B av){caps.push_back(c);while(av){int p=pop(av);B t=c;bool ok=true;while(t){int q=pop(t);if(third[p][q]&c){ok=false;break;}}if(ok)gen(c|bit(p),av&~pairconf[p]);}}
// A consists of first m directions; B is the complement. 4-bit counts, 3-bit t/o.
bool profiles[3][7][14][14][14][14][7];long long nodes=0;B mask[36],shorts[36];int t;int b[4],n[4];
void dfs(int i,B used,B seen,B overlap,int bt,int nt){nodes++;int bs=0,ns=0,o=cnt(overlap);for(int m=0;m<3;m++){bs+=b[m];ns+=n[m];profiles[m][t][bs][ns][bt-bs][nt-ns][o]=true;}
 for(int j=i;j<36;j++)if(!(used&mask[j])){B s=shorts[j];int g=j/9;b[g]+=bool(s);n[g]+=!s;dfs(j+1,used|mask[j],seen|s,overlap|(seen&s),bt+bool(s),nt+!s);b[g]-=bool(s);n[g]-=!s;}}
int main(){int li=0;for(auto d:D){vector<B>L;for(int p=0;p<27;p++){auto a=dec(p);B m=0;for(int k=0;k<3;k++){V b;for(int j=0;j<3;j++)b[j]=mod(a[j]+k*d[j]);m|=bit(code(b));}L.push_back(m);pairconf[p]|=m^bit(p);}sort(L.begin(),L.end());L.erase(unique(L.begin(),L.end()),L.end());assert(L.size()==9);for(auto l:L)lines[li++]=l;}assert(li==36);
 for(int p=0;p<27;p++)for(int q=0;q<27;q++)if(p!=q){auto a=dec(p),b=dec(q);V c;for(int i=0;i<3;i++)c[i]=mod(-a[i]-b[i]);third[p][q]=bit(code(c));}
 gen(0,(1u<<27)-1);assert(caps.size()==2404);for(B c:caps){t=cnt(c);for(int j=0;j<36;j++){shorts[j]=c&lines[j];assert(cnt(shorts[j])<=1);mask[j]=lines[j]&~c;}dfs(0,0,0,0,0,0);}
 cout<<"nodes "<<nodes<<"\n";for(int m=1;m<=3;m++){ofstream f("directional-m"+to_string(m)+".tsv");int c=0;for(int t=0;t<=6;t++)for(int b=0;b<14;b++)for(int n=0;n<14;n++)for(int bb=0;bb<14;bb++)for(int nn=0;nn<14;nn++)for(int o=0;o<=6;o++)if(profiles[m-1][t][b][n][bb][nn][o]){f<<t<<" "<<b<<" "<<n<<" "<<bb<<" "<<nn<<" "<<o<<"\n";c++;}cout<<"m "<<m<<" profiles "<<c<<"\n";}}
