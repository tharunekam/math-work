// Collect model counts and the signed literals shared by every model in the
// sole physical three-space capable of carrying an input long or short family.
struct UniqueConsequence {
    uint32_t models=0;
    set<int> common;
    array<uint16_t,13> axes{};
    vector<array<int,7>> small;
};
void projectUnique(const std::vector<Candidate>& choices,const char* countPath,const char* resultPath){
    ifstream reader(countPath,ios::binary);vector<uint16_t> upper(N*N);
    for(auto& x:upper){int a=reader.get(),b=reader.get();if(a<0||b<0)throw runtime_error("short carrier array");x=uint16_t(a|(b<<8));}
    if(reader.get()!=EOF)throw runtime_error("carrier array trailing bytes");
    map<int,UniqueConsequence> consequences;
    auto key=[](int d,int s){return N*min({d,int(rep[sumv[d][s]]),int(rep[sumv[d][negv[s]]])})+s;};
    for(const auto& h:choices){
        if(h.types.none())continue;
        array<int,13> shortKey;array<int,52> posKey,negKey;
        bool relevant=false;
        for(int j=0;j<13;j++){shortKey[j]=h.axes[j]*N;relevant|=upper[shortKey[j]]==1;}
        for(int b=0;b<52;b++){
            int d=h.axes[blocks[b].arms[0]],t=h.axes[blocks[b].hole];
            posKey[b]=key(d,t);negKey[b]=key(d,negv[t]);
            relevant|=upper[posKey[b]]==1 || upper[negKey[b]]==1;
        }
        if(!relevant)continue;
        auto record=[&](int k,uint64_t pos,uint64_t neg){
            const auto& p=patterns[k];int z=0;array<int,7> ls{};
            for(int j=0;j<13;j++)if(p.shortMask&(1<<j))ls[z++]=shortKey[j];
            if(z!=4)throw runtime_error("invalid short count");
            for(int b:p.blocks){
                const auto bit=uint64_t(1)<<b;
                if(bool(bit&pos)==bool(bit&neg))throw runtime_error("one signed block orientation required");
                ls[z++]=(bit&pos)?posKey[b]:negKey[b];
            }
            sort(ls.begin(),ls.end());
            for(int root:ls)if(upper[root]==1){
                auto& state=consequences[root];
                if(state.models==0){state.common.insert(ls.begin(),ls.end());state.axes=h.axes;}
                else{
                    if(state.axes!=h.axes)throw runtime_error("two spaces for a purported unique-supply root");
                    for(auto it=state.common.begin();it!=state.common.end();){
                        if(!binary_search(ls.begin(),ls.end(),*it))it=state.common.erase(it);else ++it;
                    }
                }
                state.models++;
                if(state.models<=4)state.small.push_back(ls);else if(state.models==5)state.small.clear();
            }
        };
        if(!h.exact.empty()){
            for(const auto& r:h.exact)if(h.types.test(r.type))record(r.type,r.positive,r.negative);
            continue;
        }
        for(int k=0;k<468;k++)if(h.types.test(k)){
            const auto& pp=patterns[k];bool touches=false;
            for(int j=0;j<13;j++)if((pp.shortMask&(1<<j))&&upper[shortKey[j]]==1)touches=true;
            for(int b:pp.blocks)if(upper[posKey[b]]==1||upper[negKey[b]]==1)touches=true;
            if(!touches)continue;
            for(int orient=0;orient<8;orient++){
                uint64_t pos=0,neg=0;
                for(int j=0;j<3;j++){auto bit=uint64_t(1)<<pp.blocks[j];if(orient&(1<<j))pos|=bit;else neg|=bit;}
                if((pos&h.positiveBlocks)==pos && (neg&h.negativeBlocks)==neg)record(k,pos,neg);
            }
        }
    }
    ofstream output(resultPath);if(!output)throw runtime_error("could not write unique roots");
    for(const auto& item:consequences){
        const auto& v=item.second;output<<item.first<<" "<<v.models;
        for(int d:v.axes)output<<" "<<d;
        output<<" "<<v.common.size();for(int x:v.common)output<<" "<<x;
        output<<" "<<v.small.size();for(const auto& r:v.small)for(auto k:r)output<<" "<<k;
        output<<"\n";
    }
    cerr<<"unique rooted signed tables projected for "<<consequences.size()<<" signed roots\n";
}
