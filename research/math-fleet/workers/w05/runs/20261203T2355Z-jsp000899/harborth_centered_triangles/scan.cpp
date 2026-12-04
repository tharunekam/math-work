#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Mask=uint64_t;
using Palette=bitset<128>;
using Field=array<long long,2>;
using Vec=array<Field,4>;
using Key=array<Field,4>;
constexpr int N=32;
Mask bit(int i){return Mask(1)<<i;}
int count_bits(Mask x){return popcount(x);}
int first(Mask x){return countr_zero(x);}
Field dot(const Vec &left,const Vec &right){
    Field result{};
    for(int i=0;i<4;i++){
        auto [a,b]=left[i];auto [c,d]=right[i];
        result[0]+=a*c+3*b*d;
        result[1]+=a*d+b*c;
    }
    return result;
}
struct Check {
    vector<Vec> fs,ts,basis;
    int edges[N][N]{},triples[N][N][N]{},C[N][N]{};
    Mask lines[N][N]{}, neighbors[N][128]{},physical{};
    int target{},budget{};
    bool built=false;
    size_t states=0,instances=0;
    Mask solution=0;
    array<Mask,4> clusters{};
    array<int,N> canonical{};
    Key eval(const Vec &v){Key k{};for(size_t a=0;a<basis.size();a++)k[a]=dot(v,basis[a]);return k;}
    void input(){
        int n,m;cin>>n>>m;if(n>128)throw length_error("distance-form capacity exceeded");fs.resize(n);ts.resize(m);
        for(auto &l:fs)for(auto &a:l)cin>>a[0]>>a[1];
        for(auto &l:ts)for(auto &a:l)cin>>a[0]>>a[1];
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){cin>>edges[i][j];edges[j][i]=edges[i][j];}
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++)cin>>triples[i][j][k];
    }
    void prepare(){
        built=false;physical=(bit(N)-1);map<Key,int> labels;vector<int> cs;
        for(const auto &f:fs){auto k=eval(f);if(k==Key{}){cs.push_back(-1);continue;}
            auto [at,ex]=labels.emplace(k,labels.size());cs.push_back(at->second);}
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
            C[i][j]=C[j][i]=cs[edges[i][j]];if(C[i][j]<0)physical&=~bit(j);
        }
        clusters.fill(0);
        for(int i=0;i<N;i++){
            int representative=i;
            for(int j=0;j<i;j++)if(C[i][j]<0){representative=j;break;}
            canonical[i]=representative;clusters[i%4]|=bit(representative);
        }
        for(Mask cluster:clusters)if(count_bits(cluster)!=8)throw logic_error("translated Harborth cluster lost distinct sites");
        for(auto&c:neighbors)fill(c,c+128,0);
        for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j&&C[i][j]>=0)neighbors[i][C[i][j]]|=bit(j);
    }
    void build_lines(){
        if(built)return;built=true;
        vector<bool> zero;for(auto&t:ts)zero.push_back(eval(t)==Key{});
        for(auto&x:lines)fill(x,x+N,0);
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++)if(zero[triples[i][j][k]]){
            lines[i][j]|=bit(k);lines[i][k]|=bit(j);lines[j][k]|=bit(i);
        }
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)lines[j][i]=lines[i][j];
    }
    bool pinned(int i,Mask v){
        int freq[N+1]{};for(auto c:neighbors[i])freq[count_bits(c&v)]++;
        int left=budget,total=0;for(int k=N;k>0&&left;k--){int p=min(left,freq[k]);left-=p;total+=p*k;}
        return total>=target-1;
    }
    Mask core(Mask anchor){
        Mask v=physical;
        while(count_bits(v)>=target){Mask bad=0;
            for(Mask t=v;t;t&=t-1){int i=first(t);if(!pinned(i,v))bad|=bit(i);}
            if(!bad)return v;
            v&=~bad;if(!(v&anchor))return 0;
        }return 0;
    }
    bool edge_bound(Mask chosen,Mask candidates,Palette used){
        int freq[128]{},with_used=0;
        for(Mask u=chosen;u;u&=u-1){int i=first(u);for(Mask w=candidates;w;w&=w-1){
            int c=C[i][first(w)];if(used.test(c))with_used++;else freq[c]++;
        }}
        int need=count_bits(chosen)*(target-count_bits(chosen))-with_used;
        if(need<=0)return true;
        int rem=budget-int(used.count());if(rem<=0)return false;
        nth_element(freq,freq+rem,freq+128,greater<int>());
        for(int j=0;j<rem;j++)need-=freq[j];return need<=0;
    }
    bool dfs(Mask chosen,Mask candidates,Palette used){
        states++;
        if(target<=24)for(Mask cluster:clusters)if((chosen&cluster)==cluster)return false;
        if(count_bits(chosen)==target){solution=chosen;return true;}
        const int need=target-count_bits(chosen);
        if(count_bits(candidates)<need)return false;
        Palette adds[N]{};
        for(Mask t=candidates;t;t&=t-1){int v=first(t);Palette f=used;
            for(Mask u=chosen;u;u&=u-1)f.set(C[v][first(u)]);
            if(int(f.count())>budget)candidates&=~bit(v);else adds[v]=f;
        }
        if(count_bits(candidates)<need||!edge_bound(chosen,candidates,used))return false;
        while(count_bits(candidates)>=need){
            int v=first(candidates); candidates&=~bit(v);Mask vc=candidates;
            for(Mask u=chosen;u;u&=u-1)vc&=~lines[v][first(u)];
            if(dfs(chosen|bit(v),vc,adds[v]))return true;
        }
        return false;
    }
    bool run(){
        prepare();
        for(target=16;target<=count_bits(physical);target+=2){budget=target/2-1;
            for(int raw:{0,16}){
                int i=canonical[raw];if(raw==16&&i==canonical[0])continue;
                Mask anchor=bit(i);
                if(!pinned(i,physical))continue;
                Mask v=core(anchor);if(!v)continue;
                instances++;build_lines();
                if(dfs(anchor,v&~anchor,Palette{}))return true;
            }
        }
        return false;
    }
};
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);Check w;w.input();int rank;long long n=0,c[5]{},hits=0;
    while(cin>>rank){w.basis.resize(rank);for(auto &v:w.basis)for(auto &q:v)cin>>q[0]>>q[1];
        if(w.run()){hits++;cout<<"CANDIDATE "<<rank<<" target "<<w.target<<" vertices "<<w.solution<<" basis";
            for(auto&v:w.basis)for(auto j:v)cout<<" "<<j[0]<<" "<<j[1];cout<<"\n";}
        c[rank]++;n++;if(n%10000==0)cerr<<n<<" strata\n";
    }
    cout<<"strata "<<n<<" rational "<<c[1]<<" irrational_lines "<<c[2]<<" planes "<<c[3]
        <<" rank_zero "<<c[4]<<" dfs_instances "<<w.instances<<" dfs_nodes "<<w.states<<" candidates "<<hits<<"\n";
}
