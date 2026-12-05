// Evaluate all remaining original native-host choices against a marked physical
// ledger. Coordinates are little-endian ternary vectors with seven digits.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int N=2187,F=3481;
struct Row {int support,id; array<pair<int,int>,13> cells;};
using Proof=vector<int>;
vector<Row> load_rows(const char* path){
    ifstream in(path); vector<Row> out; Row r;
    while(in>>r.support>>r.id){
        for(auto& [a,s]:r.cells)if(!(in>>a>>s))throw runtime_error("partial signed table");
        sort(r.cells.begin(),r.cells.end());out.push_back(r);
    }
    if(!in.eof())throw runtime_error("invalid signed-table file");return out;
}
template<class T> void array_out(const T& xs){
    cout<<"[";bool first=true;for(auto x:xs){if(!first)cout<<",";first=false;cout<<x;}cout<<"]";
}
int main(int argc,char**argv){
    if(argc!=4)throw runtime_error("usage: classify physical.bin fixed.txt all-options.txt");
    const auto parents=load_rows(argv[2]),options=load_rows(argv[3]);
    vector<uint8_t> flags(F*N);ifstream data(argv[1],ios::binary);data.read((char*)flags.data(),flags.size());
    if(!data||data.peek()!=EOF)throw runtime_error("physical flag dimensions");
    vector<uint16_t> sum(N*N);array<int,N> neg,rep;
    for(int x=0;x<N;x++)for(int y=0;y<N;y++)sum[N*x+y]=(x+y)%3+3*sum[N*(x/3)+y/3];
    auto add=[&](int x,int y){return sum[N*x+y];};
    for(int i=0;i<N;i++){neg[i]=add(i,i);rep[i]=min(i,neg[i]);}
    auto sub=[&](int x,int y){return add(x,neg[y]);};
    vector<vector<array<int,3>>> byaxis(N);
    for(int f=0;f<F;f++){
        vector<int> positive;
        for(int x=0;x<N;x++)if(flags[f*N+x]==1){
            for(int y:positive)byaxis[rep[sub(x,y)]].push_back({f,y,x});
            positive.push_back(x);
        }
    }
    vector<map<int,int>> previous;
    set<int> base_short{1},fixed;
    for(const auto& m:parents){
        fixed.insert(m.support);previous.emplace_back(m.cells.begin(),m.cells.end());
        for(auto [a,t]:m.cells)if(!t)base_short.insert(a);
    }
    const array<pair<int,int>,5> eq={{{38,85},{119,1310},{314,1260},{423,460},{870,884}}};
    map<int,Proof> cache;
    auto cell=[&](int d,int t)->const Proof&{
        int key=N*d+t;auto [it,new_cell]=cache.emplace(key,Proof{});
        if(!new_cell)return it->second;
        for(int axis:{d,rep[add(d,t)],rep[sub(d,t)]})
            for(auto [f,x,y]:byaxis[axis]){
                int z=sub(t,add(x,y));
                if(flags[f*N+z]==2){it->second={1,d,t,f,x,y,z};return it->second;}
            }
        return it->second;
    };
    auto conflict=[&](const Row& m)->Proof{
        for(int j=0;j<(int)previous.size();j++){
            // An external signed plane may itself host this mandatory native
            // support. A matching space is valid precisely for the same
            // complete signed table; only distinct spaces obey the small
            // intersection condition.
            bool same_space=true;
            for(auto [d,t]:m.cells)if(!previous[j].count(d)){same_space=false;break;}
            if(same_space){
                for(auto [d,t]:m.cells)if(previous[j].at(d)!=t)return {5,j,d,previous[j].at(d),t};
                continue;
            }
            vector<int> shared;
            for(auto [d,t]:m.cells){
                auto a=previous[j].find(d);if(a==previous[j].end())continue;
                if(t||a->second)return {2,j,d};shared.push_back(d);
            }
            if(shared.size()>1)return {3,j,shared[0],shared[1]};
        }
        for(auto [d,t]:m.cells){const auto& e=cell(d,t);if(!e.empty())return e;}
        set<int> Q=base_short;for(auto [d,t]:m.cells)if(!t)Q.insert(d);
        for(auto [u,v]:eq)if(Q.count(u)||Q.count(v)){Q.insert(u);Q.insert(v);}
        for(auto i=Q.begin();i!=Q.end();i++)for(auto j=next(i);j!=Q.end();j++)
            for(int s:{rep[add(*i,*j)],rep[sub(*i,*j)]})if(Q.count(s))return {4,*i,*j,s};
        return {};
    };
    vector<vector<int>> accepted(36);vector<map<int,Proof>> rejected(36);array<int,36> sizes{};
    for(const auto& m:options){
        if(fixed.count(m.support))continue;sizes[m.support]++;
        const auto e=conflict(m);
        if(e.empty())accepted[m.support].push_back(m.id);else rejected[m.support][m.id]=e;
    }
    bool first=true;cout<<"{\"domains\":[";
    for(int s=0;s<36;s++)if(!fixed.count(s)){
        if(!first)cout<<",";first=false;cout<<"["<<s<<","<<sizes[s]<<",";array_out(accepted[s]);cout<<"]";
    }
    cout<<"],\"narrow_evidence\":[";first=true;
    for(int s=0;s<36;s++)if(!fixed.count(s)&&accepted[s].size()<=3){
        if(!first)cout<<",";first=false;cout<<"["<<s<<",[";bool init=true;
        for(auto& [id,p]:rejected[s]){if(!init)cout<<",";init=false;cout<<"["<<id<<",";array_out(p);cout<<"]";}
        cout<<"]]";
    }
    cout<<"]}"<<endl;
}
