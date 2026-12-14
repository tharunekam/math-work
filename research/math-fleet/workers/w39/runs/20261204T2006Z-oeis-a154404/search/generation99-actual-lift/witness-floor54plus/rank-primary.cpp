// G99: exact low-late-score lift census on the G97 inventory, using precomputed normalized
// congruence masks. Original class enumerators retained at e496c8d.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;using U=uint64_t;using W=__uint128_t;
constexpr U lo=1808757749704855ULL,hi=1999999999999999ULL,center=1900000000000000ULL,M=7420738134810ULL;
U mul(U a,U b,U n){return W(a)*b%n;}
U power(U a,U e,U n){U x=1;for(a%=n;e;e>>=1,a=mul(a,a,n))if(e&1)x=mul(x,a,n);return x;}
bool prime(U n){assert(n>4093&&(n&1));U d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}for(U a:array<U,7>{2,325,9375,28178,450775,9780504,1795265022}){if(a%n==0)continue;U x=power(a,d,n);if(x==1||x==n-1)continue;bool ok=false;for(int i=1;i<s;i++){x=mul(x,x,n);if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
int main(int argc,char**argv){assert(argc==2);vector<U>f{0,1},c{1};while(f.back()<=2*center)f.push_back(f.back()+f[f.size()-2]);for(unsigned t=1;c.back()<=2*center;t++)c.push_back(W(c.back())*(4*t-2)/(t+1));map<U,int> H;U upper=~U(0);for(unsigned s=2;s<f.size();s++)for(unsigned t=1;t<c.size();t++){U h=f[s]+c[t];if(h+3<=center)++H[h];else upper=min(upper,h+2);}assert(H.size()==2107&&H.rbegin()->first+4094==lo&&hi<=upper);vector<pair<U,int>> h;int pairs=0;for(auto x:H){pairs+=x.second;if(x.first%2==0)h.push_back(x);}assert(h.size()==792&&pairs==2116);
 vector<int> ps,late,inv;for(int p=2;p<=4093;p++){bool ok=true;for(int q:ps){if(q*q>p)break;if(p%q==0){ok=false;break;}}if(!ok)continue;ps.push_back(p);if(p>37){late.push_back(p);int k=1;while((M%p)*k%p!=1)++k;inv.push_back(k);}}
 // Every q>37 exceeds the number of lifts (26). Thus each q strikes at most
 // one lift per shift. Normalize by M^-1 once for all shifts, and use a word.
 vector<vector<int>> norm(h.size(),vector<int>(late.size()));for(unsigned i=0;i<h.size();i++)for(unsigned j=0;j<late.size();j++)norm[i][j]=(h[i].first%late[j])*inv[j]%late[j];
 ofstream ranked("rank.tsv");ifstream in(argv[1]);U r,prev=0,total=0,tests=0,indexed=0,distinct=0;int k;map<int,U> hist,latehist;int classes=0;while(in>>r>>k){assert(r>prev&&r<M&&(r&1)&&k>=121&&k<=123);prev=r;classes++;U first=lo+(r+M-lo%M)%M;assert(first<=hi);int L=(hi-first)/M+1;assert(L<=26);vector<vector<U>> candidates(L),winners(L);vector<int> counts(L),scores(L);vector<int> fn(late.size());for(unsigned j=0;j<late.size();j++)fn[j]=(first%late[j])*inv[j]%late[j];int survivors=0;
 for(unsigned i=0;i<h.size();i++){auto [shift,w]=h[i];bool ok=true;for(int p:ps){if(p>37)break;if(r%p==shift%p){ok=false;break;}}if(!ok)continue;survivors++;uint32_t mask=(1U<<L)-1;for(unsigned j=0;j<late.size();j++){int d=norm[i][j]-fn[j];if(d<0)d+=late[j];if(d<L)mask&=~(1U<<d);}while(mask){int t=__builtin_ctz(mask);mask&=mask-1;scores[t]++;candidates[t].push_back(shift);}}
 assert(survivors==k);for(int t=0;t<L;t++){U n=first+U(t)*M;ranked<<n<<'\t'<<k<<'\t'<<scores[t]<<'\n';latehist[scores[t]]++;if(scores[t]<=53)continue;for(U z:candidates[t]){tests++;if(prime(n-z)){winners[t].push_back(z);counts[t]+=H.at(z);if(winners[t].size()==4)break;}}cout<<n<<'\t'<<scores[t]<<'\t'<<winners[t].size()<<'\t'<<counts[t]<<'\t';for(unsigned j=0;j<winners[t].size();j++){if(j)cout<<',';cout<<winners[t][j];}cout<<'\n';total++;indexed+=counts[t];distinct+=winners[t].size();hist[counts[t]]++;}}
 cerr<<"classes "<<classes<<" targets "<<total<<" indexed "<<indexed<<" distinct "<<distinct<<" tests "<<tests<<" min "<<hist.begin()->first<<" max "<<hist.rbegin()->first<<" zero "<<hist[0]<<'\n';for(auto[k,v]:hist)cerr<<"hist "<<k<<' '<<v<<'\n';for(auto[k,v]:latehist)cerr<<"late "<<k<<' '<<v<<'\n';}
