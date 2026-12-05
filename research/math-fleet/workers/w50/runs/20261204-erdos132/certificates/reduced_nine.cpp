// Directly audit the four nine-site representatives using the small hitting set.
#define RELAXED_DEPTH_LIBRARY
#include "relaxed_depth.cpp"
#include <set>

bool model_embedding(const Graph& g,const Model& model,unsigned id,Word& witness){
    const unsigned n=model.n;unsigned smallDeg[10][4]{},largeDeg[10][4]{};
    for(unsigned i=0;i<n;++i)for(unsigned j=0;j<n;++j)if(i!=j){++smallDeg[i][model.edges[i][j]];++largeDeg[i][g[i][j]];}
    std::array<unsigned,4> color={0,1,2,3};
    do{
        std::array<std::vector<unsigned>,10> choices;bool impossible=false;
        for(unsigned i=0;i<n;++i){
            for(unsigned j=0;j<n;++j){bool ok=true;for(unsigned c=0;c<4;++c)ok=ok && smallDeg[i][c]==largeDeg[j][color[c]];if(ok)choices[i].push_back(j);}
            if(choices[i].empty())impossible=true;
        }
        if(impossible)continue;
        Vertices visit{},mapping{};std::iota(visit.begin(),visit.end(),0);
        std::stable_sort(visit.begin(),visit.begin()+n,[&](unsigned a,unsigned b){return choices[a].size()<choices[b].size();});
        auto search=[&](auto&& self,unsigned step,unsigned used)->bool{
            if(step==n)return true;unsigned i=visit[step];
            for(unsigned j:choices[i]){if(used&(1u<<j))continue;bool ok=true;
                for(unsigned k=0;k<step;++k){unsigned a=visit[k];if(g[j][mapping[a]]!=color[model.edges[i][a]]){ok=false;break;}}
                if(ok){mapping[i]=j;if(self(self,step+1,used|(1u<<j)))return true;}
            }
            return false;
        };
        if(search(search,0,0)){
            witness=id;for(unsigned i=0;i<n;++i)witness|=Word(mapping[i])<<(16+4*i);for(unsigned c=0;c<4;++c)witness|=Word(color[c])<<(52+2*c);return true;
        }
    }while(std::next_permutation(color.begin(),color.end()));
    return false;
}
int main(int argc,char**argv){
    if(argc!=4 && argc!=5)return 2;auto models=read_models(argv[1]);std::ifstream input(argv[2]);std::ofstream out(argv[3]);
    std::set<unsigned> ids;unsigned id;while(input>>id)ids.insert(id);if(ids.empty()||!out)return 3;
    for(unsigned i=0;i<models.size();++i)if(models[i].n==7 && !models[i].kept)ids.insert(i);
    std::array<OrbitTable,8> exclusions;
    for(unsigned ident:ids){const auto&model=models.at(ident);if(model.kept || (model.n!=6 && model.n!=7))return 4;
        Vertices perm{};std::iota(perm.begin(),perm.end(),0);do{exclusions[model.n].emplace(key_for(model.edges,perm,model.n),ident);}while(std::next_permutation(perm.begin(),perm.begin()+model.n));}
    std::array<std::vector<std::pair<unsigned,Vertices>>,10> checks;
    for(unsigned n=7;n<=9;++n)for(unsigned mask=1u<<(n-1);mask<(1u<<n);++mask){unsigned size=__builtin_popcount(mask);if(size!=6&&size!=7)continue;Vertices subset{};unsigned j=0;for(unsigned i=0;i<n;++i)if(mask>>i&1)subset[j++]=i;checks[n].emplace_back(size,subset);}
    Enumerator e(models,9);std::vector<unsigned> nine;for(unsigned i=0;i<models.size();++i)if(models[i].n==9 && models[i].kept)nine.push_back(i);
    unsigned root=0;std::array<Word,4> histogram{};
    std::ofstream tables;if(argc==5){tables.open(argv[4]);if(!tables)return 5;}
    auto oldrow=[](const Graph&g,unsigned vertex){unsigned code=0;for(unsigned i=0;i<6;++i)code|=g[i][vertex]<<(2*i);return code;};
    e.acceptChild=[&](const Graph&g,unsigned n){
        for(const auto& [size,subset]:checks[n])if(exclusions[size].count(key_for(g,subset,size)))return false;
        if(argc==5 && n==7)tables<<'S'<<' '<<root<<' '<<oldrow(g,6)<<'\n';
        if(argc==5 && n==8)tables<<'P'<<' '<<root<<' '<<oldrow(g,6)<<' '<<oldrow(g,7)<<' '<<g[6][7]<<'\n';
        return true;
    };
    e.onTerminal=[&](const Graph&g){
        for(unsigned k=0;k<nine.size();++k){Word w=0;if(!model_embedding(g,models[nine[k]],nine[k],w))continue;++histogram[k];out<<root;
            for(unsigned v=6;v<=8;++v){unsigned row=0;for(unsigned i=0;i<v;++i)row|=g[i][v]<<(2*i);out<<' '<<row;}out<<' '<<w<<'\n';return;
        }
        throw std::runtime_error("accepted nine-site extension matched no retained model");
    };
    for(root=0;root<models.size();++root){if(models[root].n!=6 || ids.count(root))continue;Graph g=models[root].edges;e.extend(g,6);}
    std::cout<<"labelled extensions at 7/8/9: "<<e.counts[7]<<' '<<e.counts[8]<<' '<<e.counts[9]<<"; nine-site retained histogram";for(auto c:histogram)std::cout<<' '<<c;std::cout<<'\n';
}
