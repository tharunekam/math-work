#pragma once
#include "generic.hpp"

// Compute every translated target and all row marginals together. The
// common translation gauge allows the first row offset to be set to zero.
struct MarginalTable {
    std::array<std::array<std::uint16_t,4>,45> sets{};
};
struct Alternative {
    std::array<int,2048> id{};
    std::unordered_map<std::uint64_t,MarginalTable> tables;
    Alternative(){
        id.fill(-1);int n=0;
        for(Mask m=0;m<=full;m++)if(!(m&1)&&__builtin_popcount(m)==8)id[m]=n++;
        if(n!=45)throw std::logic_error("target count");
    }
    void accumulate(const std::array<Mask,4>& p,int n,int k,Mask covered,Offsets& o,MarginalTable& tab){
        if(k==n){
            for(int d=0;d<11;d++){
                const int idx=id[shift(covered,d)];if(idx<0)continue;
                for(int i=0;i<n;i++)tab.sets[idx][i]|=bit(mod(o[i]+d));
            }
            return;
        }
        if(k<0||k>=4)throw std::logic_error("marginal index");
        for(int d=0;d<11;d++){
            Mask s=shift(p[k],d);if(!s||(s&covered))continue;
            o[k]=d;accumulate(p,n,k+1,covered|s,o,tab);
        }
    }
    const std::array<std::uint16_t,4>& get(const std::array<Mask,4>& p,int n,Mask goal){
        static const std::array<std::uint16_t,4> empty{};
        if(id[goal]<0||!p[0])return empty;
        std::uint64_t key=n;for(Mask m:p)key=(key<<11)|m;
        auto [it,added]=tables.try_emplace(key);
        if(added){
            Offsets shift{};accumulate(p,n,1,p[0],shift,it->second);
        }
        return it->second.sets[id[goal]];
    }
    void prepare(Incidence& pair,Mask target){
        auto& values=pair.adjacency[target];
        values.assign(pair.ni*pair.nj,0);
        for(int i=0;i<pair.ni*pair.nj;i++)values[i]=get(pair.patterns[i],pair.rows.size(),target)[0]!=0;
    }
    bool supports(Lift& lift,Mask known,bool all_rows){
        std::array<std::array<std::array<Mask,6>,6>,10> edges{};
        for(int p=0;p<15;p++){
            const auto& pair=lift.pairs[p];int a=pair.i,b=pair.j;
            if(!(known&bit(a))||!(known&bit(b)))continue;
            auto& rec=get(pair.patterns[lift.selected[a]*pair.nj+lift.selected[b]],pair.rows.size(),lift.goal[p]);
            for(int t=0;t<(int)pair.rows.size();t++)edges[pair.rows[t]][a][b]=rec[t];
        }
        for(int r=0;r<10;r++){
            std::vector<int> v;for(int a:lift.active[r])if(known&bit(a))v.push_back(a);
            // Check triangles, using the linear order of fibre labels and
            // a direct sumset of the two consecutive difference masks.
            for(int i=0;i<(int)v.size();i++)for(int j=i+1;j<(int)v.size();j++)for(int k=j+1;k<(int)v.size();k++){
                int a=v[i],b=v[j],c=v[k];bool ok=false;
                Mask x=edges[r][a][b],y=edges[r][b][c],z=edges[r][a][c];
                for(Mask q=x;q;q&=q-1)if(shift(y,__builtin_ctz(q))&z){ok=true;break;}
                if(!ok)return false;
            }
            if(!all_rows||v.size()<=3)continue;
            // A surviving full table is checked by direct Cartesian
            // enumeration of all offsets relative to its first fibre.
            std::array<int,6> positions{};
            bool valid=false;
            std::uint64_t limit=1;for(int k=1;k<(int)v.size();k++)limit*=11;
            for(std::uint64_t raw=0;raw<limit&&!valid;raw++){
                std::uint64_t value=raw;bool ok=true;
                for(int k=1;k<(int)v.size();k++){
                    positions[k]=value%11;value/=11;
                    for(int j=0;j<k;j++)if(!(edges[r][v[j]][v[k]]&bit(mod(positions[k]-positions[j]))))ok=false;
                    if(!ok)break;
                }
                if(ok)valid=true;
            }
            if(!valid)return false;
        }
        return true;
    }
};
