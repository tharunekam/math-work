#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <unordered_set>
using namespace std;using M=uint64_t;using V=array<int,4>;
vector<V> P;map<V,int> ix;vector<M> L;vector<M> pairs,other;unordered_set<M> bad[15];M base;int need;long long tests;int counts[7],yes[7];long long subt[7];
V norm(V v){for(int x:v)if(x){if(x==2)for(int&i:v)i=2*i%3;break;}return v;}
V add(V a,V b,int z){for(int i=0;i<4;i++)a[i]=(a[i]+z*b[i])%3;return a;}
bool cover(M r,int k){if(!k)return true;if(popcount(r)<3*k)return false;if(bad[k].contains(r))return false;int pivot=-1;vector<M> chosen;for(M q=r;q;q&=q-1){int i=countr_zero(q);vector<M> a;for(M x:other)if((x&r)==x&&(x>>i&1)&&popcount(r)-popcount(x)>=3*(k-1))a.push_back(x);if(pivot<0||a.size()<chosen.size()){pivot=i;chosen=move(a);}if(chosen.empty())break;}for(M x:chosen)if(cover(r^x,k-1))return true;if(popcount(r)>3*k&&cover(r^(1ULL<<pivot),k))return true;bad[k].insert(r);return false;}
bool match(int j,M r,int t){if(t>=14)return true;if(t>=need){tests++;if(cover(r,14-t))return true;}if(t+(int)pairs.size()-j<need)return false;for(int a=j;a<(int)pairs.size();a++)if((pairs[a]&r)==pairs[a]&&match(a+1,r^pairs[a],t+1))return true;return false;}
void test(M S){for(M l:L)if(popcount(l&S)>=3)return;int n=popcount(S);counts[n]++;M R=((1ULL<<40)-1)^S;need=42-popcount(R);pairs.clear();other.clear();for(auto&x:bad)x.clear();for(M l:L){M x=l&R;if(popcount(x)==2)pairs.push_back(x);else other.push_back(x);}sort(pairs.begin(),pairs.end());pairs.erase(unique(pairs.begin(),pairs.end()),pairs.end());sort(other.begin(),other.end());other.erase(unique(other.begin(),other.end()),other.end());tests=0;if(match(0,R,0))yes[n]++;subt[n]+=tests;}
int main(){for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++){V v{a,b,c,d};if(v!=V{}&&norm(v)==v){ix[v]=P.size();P.push_back(v);}}set<M> ll;for(int i=0;i<40;i++)for(int j=i+1;j<40;j++)ll.insert((1ULL<<i)|(1ULL<<j)|(1ULL<<ix.at(norm(add(P[i],P[j],1))))|(1ULL<<ix.at(norm(add(P[i],P[j],2)))));L.assign(ll.begin(),ll.end());for(int i=0;i<4;i++){V v{};v[i]=1;base|=1ULL<<ix.at(v);}test(base);for(int i=0;i<40;i++)if(!(base>>i&1)){test(base|(1ULL<<i));for(int j=i+1;j<40;j++)if(!(base>>j&1))test(base|(1ULL<<i)|(1ULL<<j));}for(int n=4;n<=6;n++)cout<<n<<" caps "<<counts[n]<<" 14packs "<<yes[n]<<" matching subsets "<<subt[n]<<endl;return yes[4]||yes[5]||yes[6]||counts[4]!=1||counts[5]!=24||counts[6]!=204;}
