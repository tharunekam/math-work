#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <fstream>
#include <map>
#include <set>
#include <vector>
#include <numeric>
using V=std::vector<int>;using H=std::array<int,10>;const int hub=4,L=9,B=5;
std::ofstream sets("primary-sets.tsv");
void gen(std::set<V>&s,V&v,int d,int a,int e,int lo,int budget){if((int)v.size()==d){int sum=0,div=0;for(int x:v){sum+=x;div+=x/hub;}if(sum-hub*std::min(a,div)<=e){V w=v;for(int&x:w)x=std::min(L,x);s.insert(w);}return;}for(int x=lo;x<=budget/(d-int(v.size()));x++){v.push_back(x);gen(s,v,d,a,e,x,budget-x);v.pop_back();}}
std::vector<V> profiles(int d,int a,int e){std::set<V>s;V v;gen(s,v,d,a,e,0,hub*a+e);std::vector<V>p(s.begin(),s.end()),r;std::sort(p.begin(),p.end(),[](const V&x,const V&y){auto sx=std::accumulate(x.begin(),x.end(),0),sy=std::accumulate(y.begin(),y.end(),0);return sx!=sy?sx>sy:x>y;});for(const auto&x:p){bool dominated=false;for(const auto&y:r){bool yes=true;for(int i=0;i<d;i++)if(x[i]>y[i]){yes=false;break;}if(yes){dominated=true;break;}}if(!dominated)r.push_back(x);}std::sort(r.begin(),r.end()); for(const auto&x:s){sets<<d<<" all";for(int t:x)sets<<'\t'<<t;sets<<'\n';}for(const auto&x:r){sets<<d<<" max";for(int t:x)sets<<'\t'<<t;sets<<'\n';}std::cout<<"profiles "<<d<<" "<<s.size()<<" maximal "<<r.size()<<'\n';return r;}
H hist(const V&x,const V&y){H h{};for(int a:x)for(int b:y)h[std::min(L,a+b)]++;return h;}
int countgood(const H&h,const V&z,int* raw=nullptr){int pref[10]{};for(int j=0;j<L;j++)pref[j+1]=pref[j]+std::count(z.begin(),z.end(),j);int base=0,dp[B+1]{};for(int j=0;j<L;j++){base+=h[j]*pref[L-j];int gain[4]{};int cap=(L-j+hub-1)/hub;for(int k=1;k<=cap;k++)gain[k]=pref[L-j]-pref[std::max(0,L-j-hub*k)];for(int rep=0;rep<std::min(h[j],B);rep++)for(int b=B;b>=1;b--)for(int k=1;k<=std::min(b,cap);k++)dp[b]=std::max(dp[b],dp[b-k]+gain[k]);}if(raw)*raw=base;return base-dp[B];}
void print(const V&v){for(int a:v)std::cout<<a<<',';std::cout<<'\n';}
int main(){auto p=profiles(6,4,6),q=profiles(10,4,7),r=profiles(12,5,6);std::map<H,std::pair<V,V>> pairs;for(const auto&x:p)for(const auto&y:q)pairs.emplace(hist(x,y),std::make_pair(x,y));for(const auto&[h,xy]:pairs){sets<<"hist";for(int t:h)sets<<'\t'<<t;sets<<'\n';}sets.close();assert(sets.good());std::ofstream stream("primary-capacity.bin",std::ios::binary);std::cout<<"histograms "<<pairs.size()<<std::endl;int best=721,basebest=721,oldbest=721;V bx,by,bz;long long checks=0;for(const auto&[h,xy]:pairs)for(const auto&z:r){int raw;int g=countgood(h,z,&raw);for(int v:{raw,g}){stream.put(char(v&255));stream.put(char(v>>8));}basebest=std::min(basebest,raw);oldbest=std::min(oldbest,raw-5*12);checks++;if(g<best){best=g;bx=xy.first;by=xy.second;bz=z;}}std::cout<<"base minimum "<<basebest<<" crude expanded minimum "<<oldbest<<"\n";std::cout<<"minimum "<<best<<" checks "<<checks<<'\n';print(bx);print(by);print(bz);stream.close();assert(stream.good()&&best==250&&basebest==280&&checks==3702456);}
