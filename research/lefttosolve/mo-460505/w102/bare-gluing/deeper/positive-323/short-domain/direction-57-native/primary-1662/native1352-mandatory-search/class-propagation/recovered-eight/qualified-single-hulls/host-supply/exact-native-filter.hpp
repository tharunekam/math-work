// Exact physical native table restriction for any vector plane through an
// original nonshort direction. Include after Types/blocks/patterns are declared.
using PhysicalAxes = array<int,13>;
struct ExactChoice {
    int type;
    uint64_t positive;
    uint64_t negative;
};
map<PhysicalAxes,map<PhysicalAxes,uint64_t>> exactNativeTable;
uint64_t compulsoryMarks[N]{};
uint64_t exactRowsRead=0, exactRequiredSpaces=0, absentExactSpaces=0;
uint64_t exactModelsHit=0, inputLabelsPruned=0;
set<PhysicalAxes> visitedRequired;
void loadExactBank(const char* marksPath,const char* rowsPath) {
    ifstream marks(marksPath);
    int m, a, b, c, d, n=0;
    while(marks>>m>>a>>b>>c>>d) {
        if(m!=n++ || m>=36 || !(0<a && a<b && b<c && c<d && d<N))throw runtime_error("invalid native projective line");
        for(int q:{a,b,c,d})compulsoryMarks[q]|=uint64_t(1)<<m;
    }
    if(!marks.eof() || n!=36)throw runtime_error("incomplete native supports");
    ifstream rows(rowsPath);int id;
    while(rows>>m>>id) {
        PhysicalAxes axes{},values{};
        if(m<0 || m>=36 || id<1 || id>=8192)throw runtime_error("invalid native identifier");
        for(int j=0;j<13;j++) {
            if(!(rows>>axes[j]>>values[j]) || axes[j]<=0 || axes[j]>=N ||
               values[j]<0 || values[j]>=N || (j && axes[j-1]>=axes[j]))throw runtime_error("invalid signed native table");
        }
        auto& flags=exactNativeTable[axes][values];
        if(flags&(uint64_t(1)<<m))throw runtime_error("repeated exact physical row for one mark");
        flags|=uint64_t(1)<<m;exactRowsRead++;
    }
    if(!rows.eof() || !exactRowsRead)throw runtime_error("incomplete native rows");
}
bool compatibleExactRows(const array<int,13>& dirs,const int ok[52],Types& types,
                         vector<ExactChoice>& models,uint64_t& positive,uint64_t& negative) {
    uint64_t need=0;
    for(int d:dirs)need|=compulsoryMarks[d];
    if(!need)return true;
    exactRequiredSpaces++;
    auto axes=dirs;sort(axes.begin(),axes.end());
    if(!visitedRequired.insert(axes).second)throw runtime_error("redundant physical vector host");
    auto lookup=exactNativeTable.find(axes);
    if(lookup==exactNativeTable.end()){absentExactSpaces++;return false;}
    PhysicalAxes index{};
    for(int j=0;j<13;j++)index[j]=lower_bound(axes.begin(),axes.end(),dirs[j])-axes.begin();
    Types supported;
    positive=negative=0;
    for(const auto& record:lookup->second) {
        const auto& totals=record.first;
        if((record.second&need)!=need)continue;
        int shorts=0;uint64_t pos=0,neg=0;bool good=true;
        for(int j=0;j<13;j++) {
            if(!allowed(dirs[j],totals[index[j]]))good=false;
            if(!totals[index[j]])shorts|=1<<j;
        }
        if(!good)continue;
        for(int j=0;j<52;j++){
            auto block=blocks[j];auto hole=dirs[block.hole];
            bool p=(ok[j]&1),q=(ok[j]&2);
            for(int arm:block.arms){
                p=p&&(totals[index[arm]]==hole);
                q=q&&(totals[index[arm]]==negv[hole]);
            }
            if(p)pos|=uint64_t(1)<<j;
            if(q)neg|=uint64_t(1)<<j;
        }
        if(__builtin_popcountll(pos|neg)!=3 || __builtin_popcount((unsigned)shorts)!=4)
            throw runtime_error("native signed table does not reproduce its 3 oriented long blocks");
        int matched=0;
        for(int j=0;j<468;j++){
            auto p=patterns[j];
            if(p.shortMask!=shorts)continue;
            uint64_t set=0;for(int k:p.blocks)set|=uint64_t(1)<<k;
            if(set!=(pos|neg))continue;
            matched++;
            if(types.test(j)){supported.set(j);models.push_back({j,pos,neg});positive|=pos;negative|=neg;}
        }
        if(matched!=1)throw runtime_error("native table has no unique intrinsic pattern");
    }
    exactModelsHit+=models.size();
    inputLabelsPruned+=types.count()-supported.count();
    types=supported;
    if(types.none()){absentExactSpaces++;return false;}
    return true;
}
