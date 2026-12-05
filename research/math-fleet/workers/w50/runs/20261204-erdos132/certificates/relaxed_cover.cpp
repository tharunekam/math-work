// Compute the sets of six-site exclusions occurring in potentially realizable
// nine-site completions of a nonretained six-site parent. Bootstrap on *only*
// the four/five-site forbidden lists while enumerating.
#define RELAXED_DEPTH_LIBRARY
#include "relaxed_depth.cpp"
#include <set>

class CandidateIndex {
    std::vector<Word> ordered;
    std::array<Vertices,84> subsets{};
public:
    CandidateIndex(const std::vector<Model>& models,const std::set<unsigned>& candidates){
        for(unsigned id:candidates){
            Vertices perm{};std::iota(perm.begin(),perm.end(),0);
            do{auto k=static_cast<Word>(key_for(models[id].edges,perm,6));ordered.push_back((k<<16)|id);}
            while(std::next_permutation(perm.begin(),perm.begin()+6));
        }
        std::sort(ordered.begin(),ordered.end());ordered.erase(std::unique(ordered.begin(),ordered.end()),ordered.end());
        unsigned k=0;for(unsigned mask=0;mask<(1u<<9);++mask){
            if(__builtin_popcount(mask)!=6)continue;unsigned i=0;
            for(unsigned v=0;v<9;++v)if(mask>>v&1)subsets[k][i++]=v;
            ++k;
        }
        if(k!=84)throw std::runtime_error("subset count");
    }
    std::vector<unsigned> classify(const Graph& g)const{
        std::vector<unsigned> ids;
        for(const Vertices& subset:subsets){
            Word k=static_cast<Word>(key_for(g,subset,6));auto it=std::lower_bound(ordered.begin(),ordered.end(),k<<16);
            if(it!=ordered.end() && (*it>>16)==k)ids.push_back(*it&65535);
        }
        std::sort(ids.begin(),ids.end());ids.erase(std::unique(ids.begin(),ids.end()),ids.end());return ids;
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 2;auto models=read_models(argv[1]);std::ifstream freq(argv[2]);std::ofstream out(argv[3]);
    std::set<unsigned> candidates;unsigned id,kept;Word a,b,c;size_t lines=0;
    while(freq>>id>>kept>>a>>b>>c){if(id>=models.size()||models[id].n!=6||models[id].kept!=bool(kept))return 3;++lines;if(!kept && c)candidates.insert(id);}
    if(lines!=4946||!out)return 4;
    std::cerr<<"candidate six-site patterns "<<candidates.size()<<'\n';CandidateIndex index(models,candidates);Enumerator e(models,9);
    std::set<std::vector<unsigned>> constraints;Word total=0;
    for(unsigned parent:candidates){
        e.onTerminal=[&](const Graph&g){auto ids=index.classify(g);if(!std::binary_search(ids.begin(),ids.end(),parent))throw std::runtime_error("missing six-site parent");constraints.insert(std::move(ids));++total;};
        Graph g=models[parent].edges;e.extend(g,6);
    }
    for(const auto& constraint:constraints){for(unsigned c:constraint)out<<c<<' ';out<<'\n';}
    std::cout<<"checked "<<total<<" nine-site completions, distinct covering constraints "<<constraints.size()<<'\n';
}
