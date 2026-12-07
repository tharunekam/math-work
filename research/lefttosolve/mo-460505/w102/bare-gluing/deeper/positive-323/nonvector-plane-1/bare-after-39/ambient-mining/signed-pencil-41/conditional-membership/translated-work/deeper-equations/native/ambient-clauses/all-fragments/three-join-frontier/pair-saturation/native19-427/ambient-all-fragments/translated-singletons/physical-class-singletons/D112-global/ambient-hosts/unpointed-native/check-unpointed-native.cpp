// Independent direct audit: filter each available mark against the full current
// short set, ordinary set and cap secants. No compatibility graph or CNF is used.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <tuple>
#include <vector>
using namespace std;
constexpr int npoints = 1093, ngroups=37;
using Set=bitset<npoints>;
using Word=uint64_t;
struct Option {
    int host, mask;
    Word covers;
    array<int,4> short_points;
    Set short_set, long_set, secants;
};
struct Assignment {
    vector<int> points;
    Set short_set, long_set, secants;
    Word covered=0;
};
vector<Option> options;
array<array<array<unsigned short,2>,npoints>,npoints> extra;
int ncovered(Word g){return __builtin_popcountll(g);}
int ternary(int a,int b,int s) {
    int v=0;
    for(int p=1;p<=729;p*=3)v+=((a/p%3+s*(b/p%3)+3)%3)*p;
    return v;
}
bool can_take(const Assignment& a,const Option& o) {
    return !(a.covered&o.covers)
        && (o.short_set & (a.long_set|a.secants)).none()
        && (o.long_set & (a.short_set|a.long_set)).none()
        && (o.secants&a.short_set).none();
}
void add(Assignment& a,const Option& o) {
    if(!can_take(a,o))throw runtime_error("inconsistent candidate");
    for(int p:o.short_points)if(!a.short_set[p]) {
        for(int q:a.points)for(int v:extra[p][q])a.secants.set(v);
        a.short_set.set(p);a.points.push_back(p);
    }
    a.long_set |= o.long_set;
    a.covered |= o.covers;
}
uint64_t nodes=0,leaves=0,limit;
int depth=0;
vector<int> witness;
bool dfs(const Assignment& s,const vector<int>& before,vector<int>& chain) {
    if(nodes==limit)return false;
    nodes++;depth=max(depth,ncovered(s.covered));
    if(ncovered(s.covered)==ngroups){witness=chain;return true;}
    vector<int> allowed;allowed.reserve(before.size());array<int,ngroups> degree{};
    for(int i:before)if(can_take(s,options[i])) {
        allowed.push_back(i);
        for(Word w=options[i].covers;w;w&=w-1)degree[__builtin_ctzll(w)]++;
    }
    int g=-1;
    // Reverse tie-breaking provides a genuinely different exhaustive search tree.
    for(int j=ngroups-1;j>=0;j--)if(!(s.covered&(Word(1)<<j)) && (g<0 || degree[j]<degree[g]))g=j;
    if(!degree[g]){leaves++;return true;}
    for(auto it=allowed.rbegin();it!=allowed.rend();++it)if(options[*it].covers&(Word(1)<<g)) {
        Assignment next=s;add(next,options[*it]);chain.push_back(*it);
        bool complete=dfs(next,allowed,chain);chain.pop_back();
        if(!witness.empty())return true;
        if(!complete)return false;
    }
    return true;
}
int main(int argc,char** argv) {
    if(argc<4){cerr<<"instance base maximum_nodes [physical host quad pairs]\n";return 2;}
    int base=stoi(argv[2])-1;limit=stoull(argv[3]);if(base< -1||base>5||(argc-4)%2)return 2;
    ifstream in(argv[1]);if(!in)return 3;array<int,npoints> roots;array<int,2187> index{};
    for(int i=0;i<npoints;i++){
        in>>roots[i];int opposite=ternary(0,roots[i],-1);
        if(roots[i]<=0||opposite<=roots[i]||(i&&roots[i-1]>=roots[i]))return 3;
        index[roots[i]]=index[opposite]=i;
    }
    for(int i=0;i<npoints;i++)for(int j=0;j<i;j++){
        int x=roots[i],y=roots[j];
        extra[i][j]=extra[j][i]={static_cast<unsigned short>(index[ternary(x,y,1)]),static_cast<unsigned short>(index[ternary(x,y,-1)])};
    }
    Assignment empty;int na,n;
    in>>na;for(int i=0,x;i<na;i++){
        in>>x;for(int y:empty.points)for(int z:extra[x][y])empty.secants.set(z);
        empty.points.push_back(x);empty.short_set.set(x);
    }
    if((empty.short_set&empty.secants).any())return 4;
    in>>n;if(!in || n<1 || n>100000)return 4;options.resize(n);
    array<set<int>,ngroups> group_hosts;array<vector<int>,ngroups> group_marks;
    vector<int> all;
    for(int i=0;i<n;i++){
        auto& o=options[i];in>>o.host>>o.mask>>o.covers;int k=0;
        for(int j=0,p;j<13;j++){
            in>>p;if((o.mask>>j)&1){o.short_set.set(p);o.short_points.at(k++)=p;}
            else o.long_set.set(p);
        }
        if(k!=4||o.long_set.count()!=9||o.short_set.count()!=4)return 4;
        for(int p:o.short_points)for(int q:o.short_points)if(p<q)for(int v:extra[p][q])o.secants.set(v);
        if((o.short_set&o.secants).any())return 4;
        for(Word w=o.covers;w;w&=w-1){
            int g=__builtin_ctzll(w);group_hosts[g].insert(o.host);group_marks[g].push_back(i);
        }
        all.push_back(i);
    }
    array<vector<int>,6> bases;
    if(base>=0)for(auto& b:bases)for(int j=0;j<2;j++){
        int n;in>>n;for(int k=0,i;k<n;k++){in>>i;if(!j)b.push_back(i);}
    }
    if(!in)return 4;
    // Derive every valid mark assignment on one-host groups independently.
    vector<pair<Assignment,vector<int>>> trials={{empty,{}}};
    int compulsory=0;
    for(int g=0;g<ngroups;g++)if(group_hosts[g].size()==1){
        compulsory++;vector<pair<Assignment,vector<int>>> next;
        for(const auto& [state,ids]:trials){
            if(state.covered&(Word(1)<<g)){next.push_back({state,ids});continue;}
            for(int id:group_marks[g])if(can_take(state,options[id])){
                auto a=state;auto b=ids;add(a,options[id]);b.push_back(id);next.push_back({a,b});
            }
        }
        trials.swap(next);
    }
    set<vector<int>> recovered,supplied;
    for(auto [s,v]:trials){sort(v.begin(),v.end());recovered.insert(v);}
    for(auto v:bases){sort(v.begin(),v.end());supplied.insert(v);}
    if(base>=0 && (compulsory!=5 || recovered.size()!=6 || supplied!=recovered))return 5;
    Assignment start=empty;vector<int> chain;if(base>=0)chain=bases[base];
    for(int i:chain)add(start,options[i]);
    for(int j=4;j<argc;j+=2){
        int host=stoi(argv[j]),mask=stoi(argv[j+1]);
        auto it=find_if(options.begin(),options.end(),[=](const Option& o){return o.host==host&&o.mask==mask;});
        if(it==options.end())return 6;
        chain.push_back(it-options.begin());add(start,*it);
    }
    bool done=dfs(start,all,chain);
    cout<<"compulsory_groups "<<compulsory<<" physical_bases "<<recovered.size()<<" status "
        <<(!witness.empty()?"witness":done?"closed":"budget")<<" nodes "<<nodes<<" dead "<<leaves<<" max_groups "<<depth<<"\n";
    for(int i:witness)cout<<options[i].host<<" "<<options[i].mask<<"\n";
}
