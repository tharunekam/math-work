// Exact prime-field rank lower bounds for finite triangular-lattice frameworks.
// g++ -O3 -std=c++17 w57-vacancy-extension.cpp -o /tmp/w57-vacancy-extension
// /tmp/w57-vacancy-extension
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Pt=pair<int,int>;using Pat=vector<Pt>;
constexpr int P=1000003;
Pt add(Pt a,Pt b){return {a.first+b.first,a.second+b.second};}
Pt sub(Pt a,Pt b){return {a.first-b.first,a.second-b.second};}
int norm(Pt a){return max({abs(a.first),abs(a.second),abs(a.first+a.second)});}
Pat canon(Pat a){sort(a.begin(),a.end());Pt p=a.front();for(auto& q:a)q=sub(q,p);return a;}
Pat ball(int r){Pat a;for(int x=-r;x<=r;x++)for(int y=-r;y<=r;y++)if(norm({x,y})<=r)a.push_back({x,y});return a;}
const Pat D={{1,0},{0,1},{-1,1}};
int powmod(int a,int n){int b=1;for(;n;n>>=1,a=(long long)a*a%P)if(n&1)b=(long long)b*a%P;return b;}
struct Rank{
 int N,r=0; vector<vector<pair<int,int>>> piv;
 Rank(int n):N(n),piv(n){}
 void row(vector<int> a){assert((int)a.size()==N);for(int k=0;k<N;k++){int f=a[k];if(!f)continue;if(piv[k].empty()){int v=powmod(f,P-2);for(int j=k;j<N;j++)if(a[j])piv[k].push_back({j,(long long)a[j]*v%P});r++;return;}for(auto [j,v]:piv[k]){int q=a[j]-(long long)f*v%P;if(q<0)q+=P;a[j]=q;}}}
};
pair<int,int> patch(const Pat& v){set<Pt> h;for(auto p:v)for(auto d:ball(2))h.insert(add(p,d));for(auto p:v)h.erase(p);map<Pt,int> idx;int n=0;for(auto p:h)idx[p]=n++;Rank R(2*n);for(auto [p,i]:idx)for(auto [a,b]:D){auto it=idx.find(add(p,{a,b}));if(it==idx.end())continue;int j=it->second,c=2*a+b,d=a+2*b;vector<int> row(2*n);row[2*i]=(P-c)%P;row[2*i+1]=(P-d)%P;row[2*j]=(P+c)%P;row[2*j+1]=(P+d)%P;R.row(row);}return {n,R.r};}
pair<int,int> intervals(const Pat& v){map<Pt,vector<pair<int,int>>> rows;int k=0;for(int d=0;d<3;d++){map<int,vector<int>> lines;for(auto [i,j]:v){auto [l,t]=d==0?Pt{j,i}:d==1?Pt{i,j}:Pt{i+j,j};lines[l].push_back(t);}for(auto& [l,ts]:lines){sort(ts.begin(),ts.end());for(size_t i=1;i<ts.size();i++){int a=ts[i-1],b=ts[i];assert(b>=a+2);for(int t=a+1;t<b;t++){Pt p=d==0?Pt{t,l}:d==1?Pt{l,t}:Pt{l-t,t};rows[p].push_back({k,d==1?P-1:1});}k++;}}}Rank R(k);for(auto& [p,r]:rows){vector<int>a(k);for(auto [j,v]:r)a[j]=v;R.row(a);}return {k,R.r};}
void outpat(const Pat& v){cout<<"[";bool f=true;for(auto [i,j]:v){if(!f)cout<<",";f=false;cout<<"["<<i<<","<<j<<"]";}cout<<"]";}
int main(){set<Pat> s{{{0,0}}};Pat ring;for(auto p:ball(2))if(norm(p)==2)ring.push_back(p);for(int k=1;k<=7;k++){if(k>1){set<Pat> t;for(auto& v:s)for(auto p:v)for(auto d:ring){Pt q=add(p,d);bool good=true;for(auto z:v)if(norm(sub(q,z))<2){good=false;break;}if(good){Pat w=v;w.push_back(q);t.insert(canon(w));}}s.swap(t);}cerr<<"size "<<k<<" classes "<<s.size()<<endl;if(k<6)continue;map<int,int> pc,ic;int nbad=0;for(auto& v:s){auto [nc,ir]=intervals(v);ic[nc-ir]++;if(nc!=ir){cout<<"INTERVAL "<<k<<" "<<nc<<" "<<ir<<" ";outpat(v);cout<<"\n";}if(k<=7){auto [n,r]=patch(v);int d=2*n-3-r;assert(d>=0);pc[d]++;if(d){cout<<"PATCH "<<k<<" "<<n<<" "<<r<<" "<<nc<<" "<<ir<<" ";outpat(v);cout<<"\n";nbad++;}}}cout<<"SUMMARY "<<k<<" "<<s.size()<<" interval";for(auto [d,c]:ic)cout<<" "<<d<<":"<<c;cout<<" patch";for(auto [d,c]:pc)cout<<" "<<d<<":"<<c;cout<<endl;}}
