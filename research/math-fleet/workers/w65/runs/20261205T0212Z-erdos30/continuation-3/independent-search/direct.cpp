// Exact maximum for a finite pool of four translated logarithmic charts.
// Input: m,q,phase count,gen-class count,seed followed by q base labels
// and by one unit for each class. The translated phases are sampled.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
constexpr int MAX_N=512;
using Bits=array<uint64_t,(MAX_N+63)/64>;
struct Best {
    vector<int> marks;
    array<int,4> choices{};
};
struct Solver {
    int n,W,V;
    uint64_t nodes=0, leaves=0;
    vector<int> units,D;
    array<vector<vector<int>>,4> pieces;
    array<int,4> choice{};
    vector<int> pool,sel;
    Best best;
    void place(int start,const Bits& occupied) {
        ++nodes;
        for(int i=start;i<(int)pool.size();i++) {
            if(sel.size()+pool.size()-i<=best.marks.size()) break;
            int z=pool[i];
            Bits extra{};
            bool good=true;
            for(int x:sel){
                const int d=z-x,k=d/64;
                const uint64_t bit=UINT64_C(1)<<(d%64);
                if(occupied[k]&bit){good=false;break;}
                extra[k]|=bit;
            }
            if(!good)continue;
            for(size_t j=0;j<extra.size();j++)extra[j]|=occupied[j];
            sel.push_back(z);
            if(sel.size()>best.marks.size())best={sel,choice};
            place(i+1,extra);
            sel.pop_back();
        }
    }
    void pools(int j,int common_class){
        if(j==4){
            ++leaves;
            if(pool.size()>best.marks.size()){Bits used{};place(0,used);}
            return;
        }
        for(int t=0;t<(int)pieces[j].size();t++){
            if(common_class>=0 && t/2!=common_class)continue;
            choice[j]=t;
            auto old=pool.size();
            pool.insert(pool.end(),pieces[j][t].begin(),pieces[j][t].end());
            pools(j+1,common_class);
            pool.resize(old);
        }
    }
    void build(const array<int,4>& phases) {
        for(int j=0;j<4;j++){
            pieces[j].clear();
            for(int u:units)for(int sign:{1,-1}){
                vector<bool> on(V);
                for(int d:D)on[(phases[j]+V+(long long)V*V+(long long)sign*u*d)%V]=true;
                vector<int> v;
                for(int x=j*W;x<(j+1)*W;x++)if(on[x%V])v.push_back(x);
                pieces[j].push_back(v);
            }
        }
    }
    void arr(const auto& v){
        cout<<'[';
        for(size_t j=0;j<v.size();j++){if(j)cout<<',';cout<<v[j];}
        cout<<']';
    }
    void print_best(const Best& b){
        cout<<"{\"marks\":";arr(b.marks);cout<<",\"signed_units\":[";
        for(int j=0;j<4;j++){if(j)cout<<',';int x=b.choices[j];cout<<(x%2?-1:1)*units[x/2];}
        cout<<"]}";
    }
    void run(array<int,4> phases,int which) {
        build(phases);best={};nodes=leaves=0;
        for(int g=0;g<(int)units.size();g++)pools(0,g);
        Best common=best;
        uint64_t cn=nodes,cl=leaves;
        pools(0,-1);
        cout<<"{\"m\":"<<n<<",\"field\":"<<D.size()<<",\"trial\":"<<which<<",\"phases\":";
        arr(phases);cout<<",\"common\":";print_best(common);
        cout<<",\"independent\":";print_best(best);
        cout<<",\"common_pools\":"<<cl<<",\"independent_pools\":"<<leaves-cl;
        cout<<",\"common_nodes\":"<<cn<<",\"independent_nodes\":"<<nodes-cn<<"}"<<endl;
    }
};
int main(){
    int m,q,phases,classes;uint64_t seed;
    while(cin>>m>>q>>phases>>classes>>seed){
        assert(m>0 && 4*m*m<=MAX_N && q>2);
        Solver s;s.n=m;s.W=m*m;s.V=q*q-1;
        s.D.resize(q);for(int& x:s.D)cin>>x;
        s.units.resize(classes);for(int& u:s.units)cin>>u;
        mt19937_64 rng(seed);
        for(int i=0;i<phases;i++){
            array<int,4> p{};for(int&v:p)v=rng()%s.V;
            s.run(p,i);
        }
    }
}
