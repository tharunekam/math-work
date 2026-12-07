// Confirm simultaneous pencil hosts for the fixed short anchors and a trial
// signed native quadrangle. Unknown searches are retained at the node bound.
#define main frozenJointCensus
#include "enumerate-host-domain.cpp"
#undef main
#include <sstream>

struct Geom {
    std::array<uint16_t,13> axes;
    std::vector<int> masks;
    std::bitset<1093> points;
};
struct CoverChoice {int h, cover;};
std::vector<Geom> pool;
std::vector<int> anchor, pencil;
std::array<std::vector<int>,N> byAxis;
unsigned long long remainingNodes;
bool budgetReached=false;

bool extendPencil(int need,const std::vector<std::vector<CoverChoice>>& options,
                  std::vector<int>& picked) {
    if(!need)return true;
    if(!remainingNodes){budgetReached=true;return false;}
    --remainingNodes;
    int target=-1;
    for(int bit=0;bit<int(options.size());++bit)if(need&(1<<bit))
        if(target<0||options[bit].size()<options[target].size())target=bit;
    for(const auto& c:options[target]){
        bool ok=true;
        for(int h:picked)if((pool[h].points&pool[c.h].points).count()>1){ok=false;break;}
        if(!ok)continue;
        picked.push_back(c.h);
        if(extendPencil(need&~c.cover,options,picked))return true;
        picked.pop_back();
        if(budgetReached)return false;
    }
    return false;
}

bool supports(int s,int host,int quad){
    const auto& trial=pool[host];
    std::vector<int> wanted=anchor;
    for(int i=0;i<13;++i)if(quad&(1<<i))wanted.push_back(trial.axes[i]);
    std::sort(wanted.begin(),wanted.end());
    wanted.erase(std::unique(wanted.begin(),wanted.end()),wanted.end());
    wanted.erase(std::remove(wanted.begin(),wanted.end(),s),wanted.end());
    std::vector<int> lookup(N,-1);
    for(int i=0;i<int(wanted.size());++i)lookup[wanted[i]]=i;
    int all=(1<<wanted.size())-1;
    std::vector<int> picked;
    if(trial.points[proj[s]]){
        int cover=0;bool pivotShort=false;
        for(int i=0;i<13;++i){
            if(trial.axes[i]==s)pivotShort=quad&(1<<i);
            int j=lookup[trial.axes[i]];
            if(j>=0){if(!(quad&(1<<i)))return false;cover|=1<<j;}
        }
        if(!pivotShort)return false;
        all&=~cover;picked.push_back(host);
    }
    std::vector<std::vector<CoverChoice>> opts(wanted.size());
    std::vector<int> relevant;
    for(int j=0;j<int(wanted.size());++j)if(all&(1<<j))
        relevant.insert(relevant.end(),byAxis[wanted[j]].begin(),byAxis[wanted[j]].end());
    std::sort(relevant.begin(),relevant.end());relevant.erase(std::unique(relevant.begin(),relevant.end()),relevant.end());
    for(int ph:relevant){
        if(ph==host)continue;
        const auto& g=pool[ph];
        auto common=g.points&trial.points;
        if(common.count()>1)continue;
        if(common.any()&&picked.empty()){
            bool allowed=false;
            for(int i=0;i<13;++i)if((quad&(1<<i)) && common[proj[trial.axes[i]]])allowed=true;
            if(!allowed)continue;
        }
        int required=0,covered=0;
        for(int i=0;i<13;++i){
            int v=g.axes[i],j=lookup[v];
            if(v==s||j>=0)required|=1<<i;
            if(j>=0)covered|=1<<j;
        }
        if(!std::any_of(g.masks.begin(),g.masks.end(),[&](int m){return (m&required)==required;}))continue;
        for(int j=0;j<int(wanted.size());++j)if((all&covered)&(1<<j))opts[j].push_back({ph,covered});
    }
    return extendPencil(all,opts,picked);
}
using NativeDomains = std::map<int,std::vector<int>>;
using AxisHosts = std::array<std::vector<int>,N>;

void collectFrozenNativeGeometry(NativeDomains& native, AxisHosts& hostsAt) {
    std::set<int> groups;
    for(int d=1;d<N;++d)if(rep[d]==d){
        if(fixedSum[d]==0||forcedPlane[d]==0)anchor.push_back(d);
        int s=fixedSum[d];
        if(s>0)groups.insert(std::min({d,(int)rep[sumv[d][s]],(int)rep[sumv[d][negv[s]]]}));
    }
    for(const auto& raw:candidates)if(raw.types.any()){
        Geom g;g.axes=raw.axes;int id=pool.size();
        for(int d:g.axes){g.points.set(proj[d]);hostsAt[d].push_back(id);if(groups.count(d))native[d].push_back(id);}
        for(int t=0;t<468;++t)if(raw.types[t])g.masks.push_back(patterns[t].shortMask);
        std::sort(g.masks.begin(),g.masks.end());g.masks.erase(std::unique(g.masks.begin(),g.masks.end()),g.masks.end());
        pool.push_back(std::move(g));
    }
    if(groups.size()!=37||pool.size()!=118926)throw std::runtime_error("wrong frozen native obligations");
}

void setPencilPivot(int s, const AxisHosts& hostsAt) {
    for(auto& v:byAxis)v.clear();
    for(int id:hostsAt[s]){
        const auto& g=pool[id];int where=0;while(g.axes[where]!=s)++where;
        int any=0;for(int m:g.masks)if(m&(1<<where))any|=m;
        for(int j=0;j<13;++j)if(any&(1<<j))byAxis[g.axes[j]].push_back(id);
    }
}

#ifndef W102_NATIVE_STAR_LIBRARY
int main(int argc,char**argv){
    if(argc!=11)throw std::runtime_error("usage: short-star mask signed domain cells forced --joint-hosts input.tsv output.tsv start-axis stop-axis");
    if(frozenJointCensus(7,argv))return 1;
    NativeDomains native;
    AxisHosts hostsAt;
    collectFrozenNativeGeometry(native, hostsAt);
    std::ifstream input(argv[7]);std::ofstream out(argv[8]);std::string row;std::getline(input,row);
    int lo=std::stoi(argv[9]),hi=std::stoi(argv[10]);
    out<<"pivot\tgroup\tnative_planes\twitnesses\tunresolved\trejected\n";
    while(std::getline(input,row)){
        std::istringstream line(row);int s,hood,requested,matched,count,cover,missing;
        if(!(line>>s>>hood>>requested>>matched>>count>>cover>>missing))throw std::runtime_error("bad pivot record");
        if(s<lo||s>hi||hood<112||matched!=requested||cover!=1093)continue;
        setPencilPivot(s, hostsAt);
        for(const auto& [key,domain]:native){
            int witnesses=0,unknown=0,rejected=0;
            for(int id:domain){
                remainingNodes=3000;budgetReached=false;bool ok=false;
                for(int m:pool[id].masks){if(supports(s,id,m)){ok=true;break;}if(budgetReached)break;}
                if(ok)++witnesses;else if(budgetReached)++unknown;else ++rejected;
            }
            out<<s<<'\t'<<key<<'\t'<<domain.size()<<'\t'<<witnesses<<'\t'<<unknown<<'\t'<<rejected<<'\n';
        }
        out.flush();
    }
    if(!out||!input.eof())throw std::runtime_error("incomplete stage");
}
#endif
