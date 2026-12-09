#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <queue>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int q=13,k=14,B=15;
array<U,q> P; array<U,k+1> fact; using A=array<int,q>;
U rot(U x){return x/B+(x%B)*P[q-1];}
U canon(U x){U m=x;for(U y=rot(x);y!=x;y=rot(y))m=min(m,y);return m;}
template<class F> void enumerate(int n,F f){A a{}; auto rec=[&](auto&& self,int i,int s,U x)->void{if(i==q-1){a[i]=s;f(x+s*P[i],a);return;}for(int j=0;j<=s;j++){a[i]=j;self(self,i+1,s-j,x+j*P[i]);}};rec(rec,0,n,0);}
struct Entry{int i,n; U w;};struct Cmp{bool operator()(Entry a,Entry b)const{__uint128_t l=(__uint128_t)a.w*b.n,h=(__uint128_t)b.w*a.n;return l>h||(l==h&&a.i>b.i);}};
int main(int argc,char** argv){int r=argc>1?stoi(argv[1]):13;assert(r==12||r==13);P[0]=1;for(int i=1;i<q;i++)P[i]=P[i-1]*B;fact[0]=1;for(int i=1;i<=k;i++)fact[i]=fact[i-1]*i;
 unordered_map<U,int> ids; vector<U> codes,weight;vector<vector<int>> links,parents;
 auto get=[&](U x){auto [it,fresh]=ids.try_emplace(x,codes.size());if(!fresh)return it->second;int i=it->second;codes.push_back(x);links.emplace_back();U den=1,y=x;for(int j=0;j<q;j++){den*=fact[y%B];y/=B;}int len=1;for(y=rot(x);y!=x;y=rot(y))len++;weight.push_back(fact[r]/den*len);return i;};
 enumerate(k,[&](U x,A& a){if(canon(x)!=x)return;vector<int> v;auto del=[&](auto&& self,U y,int d,int start)->void{if(d==0){v.push_back(get(canon(y)));return;}for(int i=start;i<q;i++)if(a[i]){a[i]--;self(self,y-P[i],d-1,i);a[i]++;}};del(del,x,k-r,0);sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());int p=parents.size();for(int i:v)links[i].push_back(p);parents.push_back(move(v));});
 cerr<<"incidence "<<codes.size()<<" "<<parents.size()<<endl;
 vector<int> left;for(auto& v:links)left.push_back(v.size());vector<unsigned char> hit(parents.size()),chosen(codes.size());priority_queue<Entry,vector<Entry>,Cmp> heap;for(int i=0;i<(int)codes.size();i++)heap.push({i,left[i],weight[i]});size_t n=parents.size();while(n){assert(!heap.empty());auto a=heap.top();heap.pop();int i=a.i;if(chosen[i]||!left[i])continue;if(a.n!=left[i]){heap.push({i,left[i],weight[i]});continue;}chosen[i]=1;for(int p:links[i])if(!hit[p]){hit[p]=1;n--;for(int j:parents[p])left[j]--;}}
 vector<int> count(parents.size()),order;for(int i=0;i<(int)codes.size();i++)if(chosen[i]){order.push_back(i);for(int p:links[i])count[p]++;}sort(order.begin(),order.end(),[&](int a,int b){return weight[a]!=weight[b]?weight[a]>weight[b]:a<b;});for(int i:order)if(all_of(links[i].begin(),links[i].end(),[&](int p){return count[p]>1;})){chosen[i]=0;for(int p:links[i])count[p]--;}
 // Exact chosen-orbit weight; independent replay uses labelled vectors and bounded compositions.
 unordered_set<U> M;U expected=0,selected=0;for(int i:order)if(chosen[i]){expected+=weight[i];selected++;U x=codes[i],y=x;do{assert(M.insert(y).second);y=rot(y);}while(y!=x);}
 cerr<<"selected "<<selected<<" cost "<<expected<<endl;
 // Free discovery tables before labelled verification.
 size_t candidates=codes.size(),parent_orbits=parents.size(); ids.clear();ids.rehash(0);vector<vector<int>>().swap(links);vector<vector<int>>().swap(parents);decltype(heap)().swap(heap);
 U labelled=0,tests=0;enumerate(k,[&](U x,A& a){labelled++;array<int,q+1> suffix{};for(int i=q-1;i>=0;i--)suffix[i]=suffix[i+1]+a[i];bool yes=false;auto bounded=[&](auto&& self,int i,int s,U y)->void{if(i==q-1){if(s<=a[i]){tests++;if(M.count(y+s*P[i]))yes=true;}return;}for(int j=max(0,s-suffix[i+1]);j<=min(s,a[i]);j++)self(self,i+1,s-j,y+j*P[i]);};bounded(bounded,0,r,0);assert(yes);});
 auto choose=[](int n,int m){U w=1;for(int i=1;i<=m;i++){assert(w*(n-i+1)%i==0);w=w*(n-i+1)/i;}return w;};
 U cost=0,total=0,rank_patterns=0,seen=0;enumerate(r,[&](U x,A& a){rank_patterns++;int n=r;U w=1;for(int v:a){w*=choose(n,v);n-=v;}total+=w;if(M.count(x)){cost+=w;seen++;}});U power=1;for(int i=0;i<r;i++)power*=q;assert(cost==expected&&total==power&&seen==M.size()&&cost%q==0);
 cout<<"{\"q\":"<<q<<",\"r\":"<<r<<",\"k\":"<<k<<",\"cost\":"<<cost<<",\"denominator\":"<<total<<",\"lower_numerator\":"<<total-cost<<",\"coefficient\":"<<cost/q<<",\"labelled_parents\":"<<labelled<<",\"tests\":"<<tests<<",\"labelled_rank_patterns\":"<<rank_patterns<<",\"missing_patterns\":"<<seen<<",\"candidate_orbits\":"<<candidates<<",\"parent_orbits\":"<<parent_orbits<<",\"selected_orbits\":"<<selected<<"}"<<endl;
}
