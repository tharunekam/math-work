#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

// The Python exporter has already expressed every equation on the free coordinates
// of the shared A and B pencils. This verifier uses ordinary trit arrays throughout.
using Bits=unsigned;
using Row=std::array<unsigned char,70>;
struct Basis {
    int n=0;
    std::array<Row,69> rows{};
    std::array<bool,69> occupied{};
    std::vector<int> inserted;
    bool require(Row row){
        for(int j=0;j<n;j++){
            int a=row[j];
            if(!a)continue;
            if(!occupied[j]){
                if(a==2)for(int k=j;k<=n;k++)row[k]=(2*row[k])%3;
                occupied[j]=true; rows[j]=row; inserted.push_back(j);
                return true;
            }
            for(int k=j;k<=n;k++)row[k]=(row[k]+(3-a)*rows[j][k])%3;
        }
        return !row[n];
    }
    void revert(std::size_t h){while(inserted.size()>h){occupied[inserted.back()]=false;inserted.pop_back();}}
};
struct Choice{int slot;Bits pts;Row first,second;};
using Complete=std::array<const Choice*,10>;
struct Verifier{
    Basis basis;std::array<Bits,3> target;std::array<std::vector<Choice>,3> bank;
    std::array<std::vector<Complete>,3> complete;Complete tmp{};
    std::array<std::array<std::vector<const Choice*>,27>,3> incidence;
    void pencil(int group,Bits remaining,Bits slots){
        if(!remaining){assert(!slots);complete[group].push_back(tmp);return;}
        const int point=std::countr_zero(remaining);
        for(auto o:incidence[group][point]){
            const Bits label=1U<<o->slot;if(!(slots&label)||(o->pts&remaining)!=o->pts)continue;
            auto prev=basis.inserted.size();
            if(basis.require(o->first)&&basis.require(o->second)){
                tmp[o->slot]=o;pencil(group,remaining^o->pts,slots^label);
            }
            basis.revert(prev);
        }
    }
    bool addPencil(const Complete& a){for(auto p:a)if(!basis.require(p->first)||!basis.require(p->second))return false;return true;}
    bool apart(const Complete& a,const Complete& b){
        for(int j=1;j<10;j++)if(a[j]->pts&b[j]->pts)return false;
        for(auto u:a)for(auto v:b)if(std::popcount(u->pts&v->pts)>1)return false;
        return true;
    }
    std::array<uint64_t,6> counts{};
    void solve(){
        for(int g=0;g<3;g++){
            for(auto&v:bank[g])for(int i=0;i<27;i++)if((v.pts>>i)&1)incidence[g][i].push_back(&v);
            pencil(g,target[g],1023);
        }
        std::array<int,3> order{0,1,2};
        std::stable_sort(order.begin(),order.end(),[&](int i,int j){return complete[i].size()<complete[j].size();});
        for(const auto&a:complete[order[0]]){
            auto h=basis.inserted.size();assert(addPencil(a));
            for(const auto&b:complete[order[1]]){
                counts[0]++;if(!apart(a,b))continue;counts[1]++;
                auto h2=basis.inserted.size();if(addPencil(b)){
                    counts[2]++;for(const auto&c:complete[order[2]]){
                        counts[3]++;if(!apart(a,c)||!apart(b,c))continue;counts[4]++;
                        auto h3=basis.inserted.size();if(addPencil(c))counts[5]++;basis.revert(h3);
                    }
                }basis.revert(h2);
            }basis.revert(h);
        }
    }
};
int main(){
    int sample,perm;
    while(std::cin>>sample>>perm){
        Verifier s;std::cin>>s.basis.n;for(auto& t:s.target)std::cin>>t;
        int g;while(std::cin>>g&&g>=0){Choice c;std::string f,h;std::cin>>c.slot>>c.pts>>f>>h;
            assert(f.size()==size_t(s.basis.n+1)&&f.size()==h.size());
            c.first.fill(0);c.second.fill(0);
            for(int j=0;j<=s.basis.n;j++){c.first[j]=f[j]-'0';c.second[j]=h[j]-'0';}
            s.bank[g].push_back(c);}
        s.solve();std::cout<<sample<<' '<<perm;
        for(auto& a:s.complete)std::cout<<' '<<a.size();
        for(auto n:s.counts)std::cout<<' '<<n;std::cout<<std::endl;
    }
}
