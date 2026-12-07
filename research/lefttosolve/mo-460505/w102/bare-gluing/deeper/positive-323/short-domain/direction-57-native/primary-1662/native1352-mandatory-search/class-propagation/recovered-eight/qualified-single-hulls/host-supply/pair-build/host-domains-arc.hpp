// Shared local coordinate types and the signed table are defined by
// enumerate-host-domain.cpp before this file is included.
#include <bitset>
#include <map>

using Types = bitset<468>;
#include "exact-native-filter.hpp"
struct Candidate {
    array<uint16_t,13> axes;
    uint64_t positiveBlocks=0,negativeBlocks=0;
    Types types;
    vector<ExactChoice> exact;
};
bool jointScreen=false;
vector<Candidate> candidates;
vector<array<uint64_t,3>> arcRounds;
struct NativeColumn {
    int plane;
    vector<int> groups;
    int maybeShort=0;
};

void retainCandidate(const array<int,13>& dirs,const int ok[52],const Types& types){
    Candidate h;
    copy(dirs.begin(),dirs.end(),h.axes.begin());h.types=types;
    for(int j=0;j<52;j++){
        uint64_t bit=uint64_t(1)<<j;
        if(ok[j]&1)h.positiveBlocks|=bit;
        if(ok[j]&2)h.negativeBlocks|=bit;
    }
    if(!compatibleExactRows(dirs,ok,h.types,h.exact,h.positiveBlocks,h.negativeBlocks))return;
    candidates.push_back(h);
}

#include "short-companion-filter.hpp"

void propagateObligations(ofstream& out){
    enforceCompanions();
    vector<Types> requiresShort(8192);
    for(int m=0;m<8192;m++)for(int j=0;j<468;j++)
        if(m&patterns[j].shortMask)requiresShort[m].set(j);
    auto family=[](int d,int s){
        return N*min({d,int(rep[sumv[d][s]]),int(rep[sumv[d][negv[s]]])})+s;
    };
    map<int,int> group;
    for(int d=1;d<N;d++)if(fixedSum[d]>0){
        int k=family(d,fixedSum[d]);
        if(!group.count(k)){int g=group.size();group[k]=g;}
    }
    int G=group.size();vector<NativeColumn> native;
    vector<vector<pair<int,int>>> hits(N);
    vector<int> nativeId(candidates.size(),-1);
    for(size_t i=0;i<candidates.size();i++){
        set<int> gs;
        for(auto d:candidates[i].axes)if(fixedSum[d]>0)gs.insert(group.at(family(d,fixedSum[d])));
        if(gs.empty() || candidates[i].types.none())continue;
        int id=native.size();nativeId[i]=id;
        native.push_back({int(i),vector<int>(gs.begin(),gs.end()),0});
        for(int j=0;j<13;j++)hits[candidates[i].axes[j]].emplace_back(id,j);
    }
    vector<int> sizes(G),touched,inter(native.size()),single(native.size()),overlap(G),eligible(G);
    for(;;){
        fill(sizes.begin(),sizes.end(),0);
        for(auto& q:native){
            const auto& h=candidates[q.plane];q.maybeShort=0;
            if(h.types.none())continue;
            for(int j=0;j<13;j++)if((h.types&requiresShort[1<<j]).any())q.maybeShort|=1<<j;
            for(int g:q.groups)sizes[g]++;
        }
        if(any_of(sizes.begin(),sizes.end(),[](int z){return z==0;}))
            throw runtime_error("required long orbit has no geometric carrier");
        uint64_t changed=0,deleted=0,impactedNative=0;
        for(size_t i=0;i<candidates.size();i++){
            auto& p=candidates[i];if(p.types.none())continue;
            touched.clear();
            fill(overlap.begin(),overlap.end(),0);
            fill(eligible.begin(),eligible.end(),0);
            for(int j=0;j<13;j++)for(auto [qid,k]:hits[p.axes[j]]){
                const auto& q=native[qid];if(!q.maybeShort)continue;
                if(!inter[qid]++)touched.push_back(qid);
                single[qid]=(q.maybeShort&(1<<k))?1<<j:0;
            }
            for(int id:touched){
                const auto& q=native[id];
                for(int g:q.groups){
                    overlap[g]++;
                    if(q.plane==int(i))eligible[g]=8191;
                    else if(inter[id]==1)eligible[g]|=single[id];
                }
                inter[id]=0;
            }
            Types next=p.types;
            for(int g=0;g<G;g++)
                if(overlap[g]==sizes[g])next&=requiresShort[eligible[g]];
            if(next!=p.types){
                changed+=p.types.count()-next.count();
                if(next.none())deleted++;
                if(nativeId[i]>=0)impactedNative++;
                p.types=next;
            }
        }
        arcRounds.push_back({changed,deleted,impactedNative});
        if(!impactedNative)break;
    }
    for(const auto& h:candidates)if(h.types.any()){
        compatible++;
        int longCount=0;for(int d:h.axes)if(fixedSum[d]>0)longCount++;
        shortExcluded[longCount]++;if(longCount)fixedLongPlanes++;
        int qs=0;uint64_t longs=0;
        for(int j=0;j<468;j++)if(h.types.test(j)){
            qs|=patterns[j].shortMask;
            for(int b:patterns[j].blocks)longs|=uint64_t(1)<<b;
        }
        uint64_t exactPos=h.positiveBlocks,exactNeg=h.negativeBlocks;
        if(!h.exact.empty()){
            exactPos=exactNeg=0;
            for(const auto& model:h.exact)if(h.types.test(model.type)){
                exactPos|=model.positive;exactNeg|=model.negative;
            }
        }
        else nonnativeSignedUnion(h,physicalTests.at(&h-candidates.data()),exactPos,exactNeg);
        for(int j=0;j<13;j++)if(qs&(1<<j))carriers[h.axes[j]*N]++;
        for(int j=0;j<52;j++)if(longs&(uint64_t(1)<<j)){
            int s=h.axes[blocks[j].hole];
            for(int a:blocks[j].arms){
                if(exactPos&(uint64_t(1)<<j))carriers[h.axes[a]*N+s]++;
                if(exactNeg&(uint64_t(1)<<j))carriers[h.axes[a]*N+negv[s]]++;
            }
        }
        for(int a:h.axes){
            int x=proj[a];char bytes[2]={static_cast<char>(x&255),static_cast<char>(x>>8)};
            out.write(bytes,2);
        }
    }
}
