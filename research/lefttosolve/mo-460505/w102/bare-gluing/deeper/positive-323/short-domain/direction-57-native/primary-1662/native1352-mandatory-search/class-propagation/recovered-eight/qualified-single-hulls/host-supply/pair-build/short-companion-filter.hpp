// Exact short/short and short/long physical incompatibilities on a local signed vector host.
// Before this header, the caller has read original local block and projective direction tables.
#include <limits>
struct PairPatterns {
    array<unsigned short,13> shortBans{};
    array<uint64_t,13> positiveBans{};
    array<uint64_t,13> negativeBans{};
};
vector<int> pairColumn(N*N,-1);
vector<uint64_t> pairTable;
array<int,N> pairRow;
size_t pairWidth=0;
uint64_t deletedPairTypes=0, deletedNativeModels=0, trimmedBlockSigns=0;
vector<PairPatterns> physicalTests;
unsigned readLE(istream& src,int n){
    unsigned x=0;
    for(int i=0;i<n;i++){int b=src.get();if(b<0)throw runtime_error("short witness input");x|=unsigned(b)<<(8*i);}
    return x;
}
void loadPairTable(const char* file){
    ifstream in(file,ios::binary);if(!in)throw runtime_error("no physical pairs");
    vector<vector<unsigned>> rows;set<int> cols;int last=-1;uint64_t count=0;
    pairRow.fill(-1);
    while(in.peek()!=EOF){
        unsigned root=readLE(in,4),n=readLE(in,4);
        if(root%N)throw runtime_error("nonshort first literal");
        unsigned s=root/N;
        if(int(s)<=last || s>=N || rep[s]!=s)throw runtime_error("bad short direction");
        pairRow[s]=int(rows.size());rows.emplace_back();last=s;rows.back().reserve(n);
        for(unsigned j=0;j<n;j++){
            auto k=readLE(in,4);if(k>=N*N || (j && k<=rows.back().back()))throw runtime_error("bad signed orbit");
            rows.back().push_back(k);cols.insert(k);in.ignore(8);
            if(!in)throw runtime_error("truncated physical witness");count++;
        }
    }
    int ord=0;for(auto k:cols)pairColumn[k]=ord++;
    pairWidth=(ord+63)/64;pairTable.assign(pairWidth*rows.size(),0);
    for(size_t i=0;i<rows.size();i++)for(int k:rows[i]){
        int q=pairColumn[k];pairTable[i*pairWidth+q/64]|=uint64_t(1)<<(q%64);
    }
    if(count!=2550969 || rows.size()!=685)throw runtime_error("unexpected short-pair roster");
}
bool banned(int s,int k){
    int r=pairRow[s],c=pairColumn[k];
    return r>=0 && c>=0 && ((pairTable[size_t(r)*pairWidth+c/64]>>(c%64))&1);
}
PairPatterns localPairs(const array<uint16_t,13>& ax){
    PairPatterns p;
    for(int i=0;i<13;i++)for(int j=i+1;j<13;j++)
        if(banned(ax[i],N*ax[j]) || banned(ax[j],N*ax[i])){
            p.shortBans[i]|=1<<j;p.shortBans[j]|=1<<i;
        }
    for(int b=0;b<52;b++){
        const auto& block=blocks[b];int least=N;
        for(int j:block.arms)least=min(least,int(ax[j]));
        int t=ax[block.hole];auto bit=uint64_t(1)<<b;
        for(int i=0;i<13;i++){
            if(banned(ax[i],N*least+t))p.positiveBans[i]|=bit;
            if(banned(ax[i],N*least+negv[t]))p.negativeBans[i]|=bit;
        }
    }
    return p;
}
bool permittedSigns(const PairPatterns& table,int type,uint64_t& pos,uint64_t& neg){
    const auto& p=patterns[type];int shorts=p.shortMask;
    for(unsigned bits=shorts;bits;bits&=bits-1){
        int j=__builtin_ctz(bits);
        if(shorts&table.shortBans[j])return false;
        pos&=~table.positiveBans[j];neg&=~table.negativeBans[j];
    }
    uint64_t needed=0;for(int b:p.blocks)needed|=uint64_t(1)<<b;
    pos&=needed;neg&=needed;
    return ((pos|neg)&needed)==needed;
}
void enforceCompanions(){
    physicalTests.reserve(candidates.size());
    for(auto& h:candidates){
        physicalTests.push_back(localPairs(h.axes));const auto& pairs=physicalTests.back();
        Types keep;
        if(!h.exact.empty()){
            vector<ExactChoice> next;
            for(const auto& m:h.exact){
                auto pos=m.positive,neg=m.negative;
                if(h.types.test(m.type) && permittedSigns(pairs,m.type,pos,neg)){
                    next.push_back(m);keep.set(m.type);
                }else deletedNativeModels++;
            }
            h.exact.swap(next);
        }else{
            for(int k=0;k<468;k++)if(h.types.test(k)){
                auto pos=h.positiveBlocks,neg=h.negativeBlocks;
                if(permittedSigns(pairs,k,pos,neg))keep.set(k);
            }
        }
        deletedPairTypes+=(h.types&~keep).count();h.types&=keep;
    }
}
void nonnativeSignedUnion(const Candidate& h,const PairPatterns& pairs,uint64_t& pos,uint64_t& neg){
    uint64_t originalPos=pos,originalNeg=neg;pos=neg=0;
    for(int k=0;k<468;k++)if(h.types.test(k)){
        uint64_t x=originalPos,y=originalNeg;
        if(!permittedSigns(pairs,k,x,y))throw runtime_error("lost type retained");
        pos|=x;neg|=y;
    }
}
