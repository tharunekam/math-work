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
vector<V>P;map<V,int>ix;vector<M>L,pairs,other,inside;unordered_set<M>bad[15];M base,R;int nc=0,ok[5];long long tries[5],tests[5];int q;
V norm(V v){for(int x:v)if(x){if(x==2)for(int&i:v)i=2*i%3;break;}return v;}
V add(V a,V b,int z){for(int i=0;i<4;i++)a[i]=(a[i]+z*b[i])%3;return a;}
bool cover(M r,int k){if(!k)return true;if(popcount(r)<3*k)return false;if(bad[k].contains(r))return false;int pivot=-1;vector<M> chosen;for(M z=r;z;z&=z-1){int i=countr_zero(z);vector<M> a;for(M x:other)if((x&r)==x&&(x>>i&1)&&popcount(r)-popcount(x)>=3*(k-1))a.push_back(x);if(pivot<0||a.size()<chosen.size()){pivot=i;chosen=move(a);}if(chosen.empty())break;}for(M x:chosen)if(cover(r^x,k-1))return true;if(popcount(r)>3*k&&cover(r^(1ULL<<pivot),k))return true;bad[k].insert(r);return false;}
bool match(int j,M r,int k){if(!k)return true;if(popcount(r)<2*k)return false;if(popcount(r)>=3*k){tests[q]++;if(cover(r,k))return true;}if(3*k-popcount(r)>(int)pairs.size()-j)return false;for(int a=j;a<(int)pairs.size();a++)if((pairs[a]&r)==pairs[a]&&match(a+1,r^pairs[a],k-1))return true;return false;}
bool select(int j,M r,int k){if(!k){tries[q]++;return match(0,r,14-q);}for(int i=j;i<(int)inside.size();i++)if((inside[i]&r)==inside[i]&&select(i+1,r^inside[i],k-1))return true;return false;}
void test(M S){for(M l:L)if(popcount(l&S)>=3)return;nc++;M rest=((1ULL<<40)-1)^S;inside.clear();pairs.clear();other.clear();for(auto&x:bad)x.clear();for(M l:L){M x=l&rest;if((l&R)==l)inside.push_back(x);else if(popcount(x)==2)pairs.push_back(x);else other.push_back(x);}for(q=3;q<=4;q++)if(select(0,rest,q))ok[q]++;}
int main(){for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++){V v{a,b,c,d};if(v!=V{}&&norm(v)==v){ix[v]=P.size();if(!d)R|=1ULL<<P.size();P.push_back(v);}}set<M>ll;for(int i=0;i<40;i++)for(int j=i+1;j<40;j++)ll.insert((1ULL<<i)|(1ULL<<j)|(1ULL<<ix.at(norm(add(P[i],P[j],1))))|(1ULL<<ix.at(norm(add(P[i],P[j],2)))));L.assign(ll.begin(),ll.end());for(int i=0;i<4;i++){V v{};v[i]=1;base|=1ULL<<ix.at(v);}base|=1ULL<<ix.at(V{1,1,1,0});for(int i=0;i<40;i++)if(!((base|R)>>i&1))for(int j=i+1;j<40;j++)if(!((base|R)>>j&1))test(base|(1ULL<<i)|(1ULL<<j));cout<<"caps "<<nc<<endl;for(q=3;q<=4;q++)cout<<q<<" successes "<<ok[q]<<" inside subsets "<<tries[q]<<" eligible matching subsets "<<tests[q]<<endl;return nc!=96||ok[3]||ok[4];}
