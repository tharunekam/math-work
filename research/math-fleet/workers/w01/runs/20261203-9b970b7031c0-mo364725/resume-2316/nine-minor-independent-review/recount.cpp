// Distinct row families of simplex facets, followed by exact determinants by signed subset DP.
// Compile with g++ -std=c++17 -O3. Ground-set sizes in this computation are small.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using std::vector;
using Sets = vector<int>;
int pop(int x) { return __builtin_popcount(unsigned(x)); }
int size_ground(const Sets &rows) {
    int all=0;
    for (int v:rows) all|=v;
    return all ? 32-__builtin_clz(unsigned(all)) : 0;
}
Sets mask_columns(const Sets &rows) {
    Sets p;
    int n=rows.size();
    for(int v=0; v<size_ground(rows);++v) {
        int m=0;
        for(int i=0;i<n;++i) if(rows[i]&(1<<v)) m|=1<<i;
        if(m && m!=(1<<n)-1) p.push_back(m);
    }
    std::sort(p.begin(),p.end()); return p;
}
Sets mask_rows(const Sets &p,int n) {
    Sets rows(n);
    for(int v=0;v<(int)p.size();++v)
        for(int i=0;i<n;++i) if(p[v]&(1<<i)) rows[i]|=1<<v;
    return rows;
}
// Refine a row partition using labeled overlap sizes with every color class.
// The final exact key minimizes the vertex-incidence multiset under remaining permutations.
Sets canonical(const Sets &p,int n) {
    Sets rows=mask_rows(p,n), colors(n), degree;
    for(int m:p) degree.push_back(pop(m));
    while(true) {
        std::map<Sets,int> ids;
        vector<Sets> codes;
        for(int i=0;i<n;++i) {
            Sets overlap,weights;
            for(int j=0;j<n;++j) overlap.push_back(64*colors[j]+pop(rows[i]&rows[j]));
            for(int v=0;v<(int)p.size();++v) if(p[v]&(1<<i)) weights.push_back(degree[v]);
            std::sort(overlap.begin(),overlap.end());std::sort(weights.begin(),weights.end());
            Sets s{colors[i]};s.insert(s.end(),overlap.begin(),overlap.end());s.push_back(-1);
            s.insert(s.end(),weights.begin(),weights.end());codes.push_back(s);ids[s]=0;
        }
        int next=0;
        for(auto &v:ids) v.second=next++;
        Sets fresh; for(const auto &s:codes) fresh.push_back(ids[s]);
        if(fresh==colors)break;
        colors=fresh;
    }
    std::map<int,Sets> classes;
    for(int i=0;i<n;++i) classes[colors[i]].push_back(i);
    vector<Sets> blocks; for(const auto &kv:classes) blocks.push_back(kv.second);
    Sets best,order;
    auto rec=[&](auto self,int t)->void {
        if(t<(int)blocks.size()) {
            Sets b=blocks[t];
            do {
                order.insert(order.end(),b.begin(),b.end());
                self(self,t+1);order.resize(order.size()-b.size());
            } while(std::next_permutation(b.begin(),b.end()));
            return;
        }
        Sets permuted;
        for(int x:p) {
            int m=0;
            for(int i=0;i<n;++i) if((1<<order[i])&x) m|=1<<i;
            permuted.push_back(m);
        }
        std::sort(permuted.begin(),permuted.end());
        if(best.empty()||permuted<best)best=permuted;
    };
    rec(rec,0);
    return best;
}
Sets cofaces(const Sets &rs) {
    std::set<int> c;
    for(int i=0;i<(int)rs.size();++i) for(int j=0;j<i;++j)
        if(pop(rs[i]^rs[j])==2)c.insert(rs[i]|rs[j]);
    return Sets(c.begin(),c.end());
}
bool viable(const Sets &rs) {
    Sets c=cofaces(rs);
    if(c.size()<rs.size())return false;
    for(int v:rs) {
        int k=0;for(int t:c)k+=(v&t)==v;
        if(k<2)return false;
    }
    return true;
}
std::map<int,long long> hist[10];
Sets witness_rows,witness_cols;
int det(const Sets &r,const Sets &c) {
    int n=r.size();vector<int> dp(1<<n);
    dp[0]=1;
    for(int m=0;m<(1<<n)-1;++m) {
        int i=pop(m);if(!dp[m])continue;
        for(int j=0;j<n;++j) {
            if((m>>j)&1 || (r[i]&c[j])!=r[i])continue;
            int omitted=c[j]^r[i]; assert(pop(omitted)==1);
            int minus=pop(r[i]&(omitted-1))+pop(m>>(j+1));
            dp[m|(1<<j)]+= (minus&1)?-dp[m]:dp[m];
        }
    }
    return std::abs(dp.back());
}
void census(const Sets &rs) {
    int n=rs.size();auto tops=cofaces(rs);Sets cols,deg(n);
    auto go=[&](auto rec,int start)->void {
        if((int)cols.size()==n) {
            if(*std::min_element(deg.begin(),deg.end())<2)return;
            int z=det(rs,cols);hist[n][z]++;
            if(n==8&&z==3) {witness_rows=rs;witness_cols=cols;}
            return;
        }
        for(int k=start;k<=(int)tops.size()-(n-(int)cols.size());++k) {
            int c=tops[k];cols.push_back(c);
            for(int i=0;i<n;++i)deg[i]+=(c&rs[i])==rs[i];
            rec(rec,k+1);
            for(int i=0;i<n;++i)deg[i]-=(c&rs[i])==rs[i];
            cols.pop_back();
        }
    };
    go(go,0);
}
void json_array(const Sets &s) {
    std::cout<<"[";for(int i=0;i<(int)s.size();++i) std::cout<<(i?",":"")<<s[i];std::cout<<"]";
}
void json_hist(const std::map<int,long long> &h) {
    std::cout<<"{";bool comma=false;for(auto [k,n]:h) {std::cout<<(comma?",":"")<<"\""<<k<<"\":"<<n;comma=true;} std::cout<<"}";
}
int main(){
    std::set<Sets> olds{{}};
    Sets seeds;long long expanded=0,eligible=0,drop_common=0,viable_raw=0;
    for(int n=2;n<=8;++n) {
        std::set<Sets> raw,children;
        for(const auto &p:olds) {
            Sets old=mask_rows(p,n-1);
            int common=1<<size_ground(old),fresh=common<<1;
            for(int &v:old)v|=common;
            int universe=(fresh<<1)-1;
            std::set<int> neighbors;
            for(int r:old) for(int rem=r;rem;rem&=rem-1)
                for(int add=universe&~r;add;add&=add-1)
                    neighbors.insert((r^(rem&-rem))|(add&-add));
            for(int v:old)neighbors.erase(v);
            for(int s:neighbors) {
                if(n==8) {
                    ++expanded;
                    std::set<int> shared;
                    for(int r:old)if(pop(r^s)==2)shared.insert(r|s);
                    if(shared.size()<2)continue;
                    ++eligible;
                    if(!(s&common))++drop_common;
                }
                Sets rows=old;rows.push_back(s);
                if(n==8&&!viable(rows))continue;
                raw.insert(mask_columns(rows));
            }
        }
        if(n==8)viable_raw=raw.size();
        for(const auto &q:raw) children.insert(canonical(q,n));
        for(const auto &q:children) census(mask_rows(q,n));
        std::cerr<<"order "<<n<<" families "<<children.size()<<"\n";
        olds.swap(children);seeds.push_back(olds.size());
    }
    assert(hist[8][3]==1);
    Sets padded=witness_rows,cols=witness_cols;
    int c=1<<size_ground(cols);
    for(int &r:padded) r|=c;
    for(int &t:cols) t|=c;
    std::set<int> allr;
    for(int t:cols) for(int rem=t;rem;rem&=rem-1)allr.insert(t^(rem&-rem));
    for(int r:padded)allr.erase(r);
    int border_count=0;
    for(int v:allr) {
        Sets rr=padded;rr.push_back(v);
        // Enumerate every (old top-size)-subset of the padded witness's entire ground.
        // New top has at least two incident rows, so cannot contain a new external vertex.
        int size=pop(cols[0]);
        for(int t=1;t<(c<<1);++t) {
            if(pop(t)!=size || std::find(cols.begin(),cols.end(),t)!=cols.end())continue;
            Sets cc=cols;cc.push_back(t);
            if(!std::all_of(rr.begin(),rr.end(),[&](int a){
                return std::count_if(cc.begin(),cc.end(),[&](int b){return (a&b)==a;})>=2;}))continue;
            if(!std::all_of(cc.begin(),cc.end(),[&](int b){
                return std::count_if(rr.begin(),rr.end(),[&](int a){return (a&b)==a;})>=2;}))continue;
            hist[9][det(rr,cc)]++;border_count++;
        }
    }
    std::cout<<"{\n\"row_families_orders_2_to_8\":";json_array(seeds);
    std::cout<<",\n\"histograms\":{";
    for(int n=2;n<=9;++n){if(n!=2)std::cout<<",";std::cout<<"\""<<n<<"\":";json_hist(hist[n]);}
    std::cout<<"},\n\"all_last_neighbor_trials\":"<<expanded<<",\n\"two_coface_trials\":"<<eligible
      <<",\n\"two_coface_trials_losing_common_label\":"<<drop_common<<",\n\"viable_labeled_patterns\":"<<viable_raw
      <<",\n\"border_rows\":"<<allr.size()<<",\n\"border_squares\":"<<border_count<<",\n\"unique_order8_rows\":";
    json_array(witness_rows);std::cout<<",\n\"unique_order8_columns\":";json_array(witness_cols);std::cout<<"\n}\n";
}
