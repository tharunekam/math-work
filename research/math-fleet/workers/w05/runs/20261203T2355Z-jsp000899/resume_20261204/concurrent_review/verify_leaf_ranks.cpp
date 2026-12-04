// Independent integer rank sieve for the cyclic thirteen-endpoint shapes.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Triple = array<int,3>;
using Word = array<int,13>;
int ix(int i) {return (i+26)%13;}
string serial(const vector<int>& v) {
    string s; for (int x:v) s+=char('0'+x); return s;
}
template<class T> bool leq(const T& a,const T& b) {
    for (size_t i=0;i<a.size();i++) if (a[i]>b[i]) return false;
    return true;
}
Triple cross(const Triple& a,const Triple& b) {
    return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};
}
array<long,4> totals{};
struct Graph {
    int n;
    vector<int> leaves,core;
    vector<pair<int,int>> sites;
    array<array<bool,13>,13> adjacency{};
    array<bool,13> short_diameter{},long_diameter{};
    array<vector<int>,13> gap;
    Graph(const vector<int>& m): n(m.size()),leaves(m),core(n) {
        const int h=n/2;
        for (int j=0;j<n;j++) {
            core[j]=sites.size(); sites.emplace_back(j,0);
            int parent=(j+n-h)%n;
            for(int k=1;k<=m[parent];k++) sites.emplace_back(parent,k);
        }
        auto add=[&](int i,int j){adjacency[i][j]=adjacency[j][i]=true;};
        for(int j=0;j<n;j++) {
            add(core[j],core[(j+h)%n]);
            for(int p=0;p<=m[j];p++) gap[core[j]].push_back(ix(core[(j+h)%n]+p));
        }
        for(int j=0;j<13;j++) if(sites[j].second) add(j,core[sites[j].first]);
        for(int j=0;j<13;j++) {
            short_diameter[j]=adjacency[j][ix(j+5)];
            long_diameter[j]=adjacency[j][ix(j+6)];
        }
    }
    bool viable() const {
        for(int j=0;j<13;j++) if(!long_diameter[j] && !long_diameter[ix(j-6)]) return false;
        return true;
    }
    int upper(int start,int span) const {
        int rank=8;
        for(int length:{5,6})
            for(int back=0;back<=length-span;++back){
                int i=ix(start-back);
                if(length==6 && long_diameter[i])continue;
                int ceiling=length==6?7:short_diameter[i]?8:7;
                rank=min(rank,ceiling-length+span);
            }
        return rank;
    }
    void enumerate() const {
        Word b{};
        array<long,4> survivors{};
        auto assign=[&](auto&& self,int pos)->void {
            if(pos<13) {
                for(int rank=1;rank<=upper(pos,1);rank++) {
                    b[pos]=rank; self(self,pos+1);
                }
                return;
            }
            set<int> distinct(b.begin(),b.end());
            if(distinct.size()<3) return;
            bool fourth=distinct.count(4);
            set<array<int,2>> pairs;
            auto pair_at=[&](int i,int j) {
                int x=b[ix(i)], y=b[ix(j)];
                pairs.insert({min(x,y),max(x,y)});
            };
            for(int i=0;i<13;i++) {
                if(short_diameter[i])pair_at(i-1,i+5);
                if(b[i]==4)for(int j=i-4;j<i;j++)pair_at(j,j+5);
            }
            for(auto p:pairs)for(auto q:pairs)if(p!=q && leq(p,q))return;
            array<array<int,6>,13> key{};
            Word low{},high{};
            set<array<int,2>> sums;
            for(int i=0;i<13;i++){
                const int left=b[ix(i-1)],right=b[i];
                key[i][0]=min(left,right);key[i][1]=max(left,right);
                for(int j:gap[i])
                    for(int s=1;s<=4;s++) key[i][s+1]-=(b[j]>=s);
                low[i]=key[i][1]+1; high[i]=upper(ix(i-1),2);
                if(!fourth && gap[i].empty() && high[i]==3)
                    sums.insert({key[i][0]-1,key[i][1]-1});
            }
            // Iterate all difference constraints until stable. Equal keys have equal lower bounds.
            for(int pass=0;pass<13;pass++){
                bool changed=false;
                for(int i=0;i<13;i++)for(int j=0;j<13;j++)
                    if(i!=j && leq(key[i],key[j])){
                        const int value=low[i]+int(key[i]!=key[j]);
                        if(value>low[j]){low[j]=value;changed=true;}
                    }
                if(!changed)break;
            }
            for(int i=0;i<13;i++)if(low[i]>high[i])return;
            if(fourth){survivors[3]++;return;}
            vector<array<int,2>> sumtypes(sums.begin(),sums.end());
            vector<Triple> rel;
            auto choose=[&](auto&& next,size_t k)->void {
                if(k<sumtypes.size()){
                    auto [a,c]=sumtypes[k];
                    for(int target=c+1;target<3;target++){
                        Triple r{};r[a]++;r[c]++;r[target]--;
                        rel.push_back(r);next(next,k+1);rel.pop_back();
                    }
                    return;
                }
                if(rel.empty()){survivors[0]++;return;}
                for (auto s:rel){
                    Triple ray=cross(rel[0],s);
                    if(ray==Triple{})continue;
                    if(ray[0]<0)for(int& v:ray)v=-v;
                    if(ray[0]<=0||ray[1]<=ray[0]||ray[2]<=ray[1])return;
                    for(auto t:rel)if(inner_product(t.begin(),t.end(),ray.begin(),0)!=0)return;
                    survivors[2]++;return;
                }
                survivors[1]++;
            };
            choose(choose,0);
        };
        assign(assign,0);
        for(int i=0;i<4;i++)totals[i]+=survivors[i];
        if(accumulate(survivors.begin(),survivors.end(),0L)>0){
            cout<<serial(leaves);
            for(long count:survivors)cout<<" "<<count;
            cout<<"\n";
        }
    }
};
int main(){
    for(int n:{5,7,9,11}){
        vector<int> m(n);
        auto visit=[&](auto&& self,int i,int remain)->void {
            if(i<n){
                for(m[i]=0;m[i]<=min(remain,2);m[i]++)self(self,i+1,remain-m[i]);
                return;
            }
            if(remain)return;
            vector<int> copy=m;
            for(int direction=0;direction<2;direction++){
                for(int k=0;k<n;k++){
                    if(copy<m)return;
                    rotate(copy.begin(),copy.begin()+1,copy.end());
                }
                reverse(copy.begin(),copy.end());
            }
            Graph graph(m);
            if(graph.viable())graph.enumerate();
        };
        visit(visit,0,13-n);
    }
    cout<<"Total for zero, one, two angular relations, then rank four:";
    for(long count:totals)cout<<" "<<count;
    cout<<"\n";
    assert((totals==array<long,4>{48,52,0,2}));
}
