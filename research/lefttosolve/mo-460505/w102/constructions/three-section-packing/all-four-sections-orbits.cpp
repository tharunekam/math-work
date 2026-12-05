#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
int add(int a,int b){int c=0,t=1;for(int i=0;i<4;i++,t*=3,a/=3,b/=3)c+=(a+b)%3*t;return c;}int norm(int a){return min(a,add(a,a));}
vector<int>P;int idx[81];vector<U>LR,LE;
U bit(int a){return 1ULL<<idx[a];}int pc(U a){return __builtin_popcountll(a);}int lb(U a){return __builtin_ctzll(a);} U line(int a,int b){return bit(a)|bit(b)|bit(norm(add(a,b)))|bit(norm(add(a,add(b,b))));}
long long calls=0;
bool pack(vector<U> const& fs,U avail,int k){++calls;if(k==0)return true;if(pc(avail)<2*k||(int)fs.size()<k)return false;int cnt[40]={};U cover=0;for(U f:fs){cover|=f;for(U x=f;x;x&=x-1)cnt[lb(x)]++;}if(pc(cover)<2*k)return false;int p=-1;for(U x=cover;x;x&=x-1){int i=lb(x);if(p<0||cnt[i]<cnt[p])p=i;}U pivot=1ULL<<p;vector<U>next;for(U f:fs)if(f&pivot){next.clear();for(U g:fs)if(!(f&g))next.push_back(g);if(pack(next,avail&~f,k-1))return true;}if(pc(cover)>2*k){next.clear();for(U f:fs)if(!(f&pivot))next.push_back(f);if(pack(next,avail&~pivot,k))return true;}return false;}
vector<U>caps;void grow(U s,U cand){caps.push_back(s);while(cand){int i=lb(cand);U t=1ULL<<i;cand^=t;U forb=0;for(U x=s;x;x&=x-1)forb|=line(P[i],P[lb(x)]);grow(s|t,cand&~forb);}}
int main(){for(int a=1;a<81;a++)if(norm(a)==a){idx[a]=P.size();P.push_back(a);}set<U> ls;for(int a:P)for(int b:P)if(a<b)ls.insert(line(a,b));for(U l:ls){if(l<1ULL<<13)LR.push_back(l);else LE.push_back(l);}assert(P.size()==40&&LR.size()==13&&LE.size()==117);U all=(1ULL<<40)-1,rm=(1ULL<<13)-1;
U base=bit(1)|bit(3)|bit(9)|bit(27),cand=all&~base;for(U x=base;x;x&=x-1)for(U y=x&(x-1);y;y&=y-1)cand&=~line(P[lb(x)],P[lb(y)]);grow(base,cand);// Signed permutation matrices preserve the four basis directions. Quotient caps by
// this group before point packing; count the original normalized caps as multiplicities.
vector<array<int,40>> maps;array<int,4> perm={0,1,2,3};do{for(int sign=0;sign<8;sign++){array<int,40> m;for(int j=0;j<40;j++){int a=P[j],z=0,pow3[]={1,3,9,27};for(int k=0;k<4;k++){int digit=(a/pow3[k])%3;int factor=(sign>>k&1)?2:1;z+=((factor*digit)%3)*pow3[perm[k]];}m[j]=idx[norm(z)];}maps.push_back(m);}}while(next_permutation(perm.begin(),perm.end()));assert(maps.size()==192);
map<U,int> mult;for(U cap:caps){U canon=cap;for(auto const& m:maps){U t=0;for(U x=cap;x;x&=x-1)t|=1ULL<<m[lb(x)];canon=min(canon,t);}mult[canon]++;}
map<pair<int,int>,int> count,orbits;for(auto [cap,multiplicity]:mult){int n=pc(cap);assert(n<=10);vector<U> fs;for(U l:ls)fs.push_back(l&~cap);int k=15;while(k>=14&&!pack(fs,all&~cap,k))--k;count[{n,k}]+=multiplicity;orbits[{n,k}]++;}for(auto [x,c]:count)cout<<x.first<<" "<<x.second<<" "<<c<<endl;for(auto [x,c]:orbits)cerr<<"orbits "<<x.first<<" "<<x.second<<" "<<c<<endl;cerr<<"nodes "<<calls<<endl;
}
