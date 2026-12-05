// Extend each six-site orbit while enforcing only the four- and five-site
// forbidden subgraphs. Exact histogram per starting orbit, labelled extensions.
#define main full_witness_program
#include "make_witnesses.cpp"
#undef main
#include <functional>

using Byte = std::uint8_t;
struct Test {
    unsigned length;
    std::array<unsigned,4> indices;
    const Byte* allowed;
};
struct Enumerator {
    std::array<std::vector<Byte>,5> predicates;
    unsigned stop;
    std::function<void(const Graph&)> onTerminal;
    std::function<bool(const Graph&,unsigned)> acceptChild;
    std::array<Word,11> counts{};
    std::array<std::vector<Vertices>,11> allSubsets;
    explicit Enumerator(const std::vector<Model>& models,unsigned stopping) : stop(stopping) {
        auto orbit=index_orbits(models,5);
        for(unsigned len=3;len<=4;++len){
            auto &ok=predicates[len]; unsigned inner=len*(len-1)/2,rows=1u<<(2*len);
            ok.resize((1u<<(2*inner))*rows);
            Vertices pos{}; std::iota(pos.begin(),pos.end(),0);Graph graph{};
            for(unsigned base=0;base<(1u<<(2*inner));++base){
                unsigned digits=base;
                for(unsigned i=0;i<len;++i)for(unsigned j=i+1;j<len;++j){graph[i][j]=digits&3;digits>>=2;}
                for(unsigned row=0;row<rows;++row){
                    for(unsigned i=0;i<len;++i)graph[i][len]=(row>>(2*i))&3;
                    auto it=orbit[len+1].find(key_for(graph,pos,len+1));
                    ok[base*rows+row]=(it==orbit[len+1].end() || models[it->second&65535].kept);
                }
            }
        }
        for(unsigned n=6;n<stop;++n)for(unsigned mask=1;mask<(1u<<n);++mask){
            unsigned len=__builtin_popcount(mask);if(len!=3&&len!=4)continue;
            Vertices s{};unsigned j=0;for(unsigned i=0;i<n;++i)if(mask&(1u<<i))s[j++]=i;
            s[4]=len;allSubsets[n].push_back(s);
        }
    }
    void extend(Graph& g,unsigned n){
        if(n>=stop){if(onTerminal)onTerminal(g);return;}
        std::array<std::vector<Test>,10> tests;
        for(const Vertices& s:allSubsets[n]){
            unsigned len=s[4],base=0,exp=0;
            for(unsigned i=0;i<len;++i)for(unsigned j=i+1;j<len;++j){base|=g[s[i]][s[j]]<<exp;exp+=2;}
            Test t{len,{},predicates[len].data()+(base<<(2*len))};
            std::copy_n(s.begin(),len,t.indices.begin());tests[s[len-1]].push_back(t);
        }
        auto next=[&](auto&& self,unsigned i)->void {
            if(i==n){if(!acceptChild || acceptChild(g,n+1)){++counts[n+1];extend(g,n+1);}return;}
            for(unsigned c=0;c<4;++c){
                g[i][n]=g[n][i]=c;bool valid=true;
                for(const auto& t:tests[i]){
                    unsigned word=0;
                    for(unsigned j=0;j<t.length;++j)word|=g[t.indices[j]][n]<<(2*j);
                    if(!t.allowed[word]){valid=false;break;}
                }
                if(valid)self(self,i+1);
            }
        };
        next(next,0);
    }
};

#ifndef RELAXED_DEPTH_LIBRARY
int main(int argc,char**argv){
    if(argc<4||argc>5)return 2;
    auto models=read_models(argv[1]);unsigned stop=std::stoul(argv[2]),max=argc==5?std::stoul(argv[4]):100000;
    if(stop<7||stop>10)return 2;
    Enumerator e(models,stop); std::ofstream out(argv[3]);if(!out)return 1;
    unsigned done=0;std::array<Word,11> total{};
    for(unsigned id=0;id<models.size()&&done<max;++id){
        const auto& model=models[id];if(model.n!=6)continue;
        Graph g=model.edges;e.counts.fill(0);e.extend(g,6);
        out<<id<<' '<<model.kept;for(unsigned k=7;k<=stop;++k){out<<' '<<e.counts[k];total[k]+=e.counts[k];}out<<'\n';
        if(++done%100==0){out.flush();std::cerr<<done;for(unsigned k=7;k<=stop;++k)std::cerr<<' '<<total[k];std::cerr<<'\n';}
    }
    std::cout<<"parents "<<done<<"; extension totals";for(unsigned k=7;k<=stop;++k)std::cout<<' '<<total[k];std::cout<<'\n';
}

#endif
