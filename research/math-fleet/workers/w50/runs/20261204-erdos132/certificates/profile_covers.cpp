// Emit exactly the obstruction words needed to cover unsupported incoming profiles
// and unsupported pairs of profiles. Only subsets using all added sites are needed.
#define main original_witness_main
#include "make_witnesses.cpp"
#undef main
#include <set>
#include <sstream>
#include <unordered_set>

struct Queries {
    std::array<OrbitTable,8> lookups;
    std::array<std::array<std::unordered_set<Key,Hash>,3>,8> projections;
    const std::vector<Model>& models;
    Queries(const std::vector<Model>& all,const std::set<unsigned>& selected):models(all){
        for(unsigned id=0;id<models.size();++id){const auto&m=models[id];if(m.kept || !(m.n==4 || m.n==5 || (m.n==6&&selected.count(id)) || m.n==7))continue;
            Vertices v{};std::iota(v.begin(),v.end(),0);
            do{Word ref=id;for(unsigned i=0;i<m.n;++i)ref|=Word(i)<<(16+4*v[i]);
                lookups[m.n].try_emplace(key_for(m.edges,v,m.n),ref);
                for(unsigned t=1;t<=2;++t)projections[m.n][t].insert(key_for(m.edges,v,m.n-t));
            }while(std::next_permutation(v.begin(),v.begin()+m.n));
        }
    }
    using Prepared=std::vector<std::pair<unsigned,Vertices>>;
    Prepared prepare(const Graph&g,unsigned t){Prepared result;
        for(unsigned m=4;m<=7;++m)for(unsigned mask=0;mask<64;++mask){unsigned old=m-t;if(__builtin_popcount(mask)!=int(old))continue;
            Vertices v{};unsigned j=0;for(unsigned i=0;i<6;++i)if(mask>>i&1)v[j++]=i;
            if(!projections[m][t].count(key_for(g,v,old)))continue;
            for(unsigned i=0;i<t;++i)v[j++]=6+i;result.emplace_back(m,v);
        }
        return result;
    }
    Word find(const Prepared& qs,const Graph&g){
        for(const auto &[m,v]:qs){auto it=lookups[m].find(key_for(g,v,m));if(it!=lookups[m].end())return project(models,it->second,v,g);}
        return 0;
    }
};
struct StageData{std::vector<unsigned> single;std::unordered_set<Word> pair;};
Word pairCode(unsigned x,unsigned y,unsigned c){return (Word(x)<<14)|(Word(y)<<2)|c;}
void setProfile(Graph&g,unsigned endpoint,unsigned code){for(unsigned i=0;i<6;++i)g[i][endpoint]=g[endpoint][i]=code>>(2*i)&3;}
void writeGroup(std::ostream& stream,unsigned id,unsigned stage,const std::unordered_set<Word>& set){
    put_word(stream,id);put_word(stream,stage);put_word(stream,set.size());std::vector<Word> list(set.begin(),set.end());std::sort(list.begin(),list.end());for(Word w:list)put_word(stream,w);
}
int main(int argc,char**argv){
    if(argc<5||argc>6)return 2;auto models=read_models(argv[1]);std::ifstream chosen(argv[2]),table(argv[3]);std::ofstream out(argv[4],std::ios::binary);if(!chosen||!table||!out)return 3;
    unsigned id,x,y,c,limit=argc>5?std::stoul(argv[5]):100000;std::set<unsigned> excluded;while(chosen>>id)excluded.insert(id);
    std::vector<StageData> data(models.size());char tag;
    while(table>>tag>>id>>x){if(tag=='S')data.at(id).single.push_back(x);else if(tag=='P'){table>>y>>c;data.at(id).pair.insert(pairCode(x,y,c));}else return 4;}
    Queries query(models,excluded);std::array<Word,3> total{},kept{},distinct{};unsigned done=0;
    for(unsigned root=0;root<models.size()&&done<limit;++root){if(models[root].n!=6||excluded.count(root))continue;
        auto& recorded=data[root];Graph g=models[root].edges;auto q1=query.prepare(g,1),q2=query.prepare(g,2);
        std::array<bool,4096> retained{};for(unsigned r:recorded.single)retained[r]=true;
        std::unordered_set<Word> words;
        for(unsigned r=0;r<4096;++r){setProfile(g,6,r);Word w=query.find(q1,g);if((w==0)!=retained[r])throw std::runtime_error("single table mismatch");++total[1];if(w)words.insert(w);else ++kept[1];}
        writeGroup(out,root,1,words);distinct[1]+=words.size();words.clear();
        for(unsigned a:recorded.single){setProfile(g,6,a);for(unsigned b:recorded.single){setProfile(g,7,b);for(unsigned shade=0;shade<4;++shade){g[6][7]=g[7][6]=shade;Word w=query.find(q2,g);
            if((w==0)!=bool(recorded.pair.count(pairCode(a,b,shade))))throw std::runtime_error("pair table mismatch");++total[2];if(w)words.insert(w);else ++kept[2];}}}
        writeGroup(out,root,2,words);distinct[2]+=words.size();
        if(++done%250==0){out.flush();std::cerr<<done<<" roots, "<<total[2]<<" pair cases\n";}
    }
    std::cout<<done<<" roots; singles "<<total[1]<<" retained "<<kept[1]<<" distinct words "<<distinct[1]<<"; pairs "<<total[2]<<" retained "<<kept[2]<<" distinct words "<<distinct[2]<<'\n';
    return out?0:5;
}
