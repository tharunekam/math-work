// Coordinate-pair and star block descent for targeted counterexample testing.
#define main pair_search_program
#include "../erdos86-pair-challenge/pair_search.cpp"
#undef main
#include <fstream>
#include <sstream>
#include <string>
#include <map>

struct StarChoice {int k,cost;unsigned s;};
std::vector<StarChoice> star_choices(const Graph& g,int v){
    int conflict[7]={}, neighbor[7]={};
    for(int i=0;i<n;++i){
        for(int d=0;d<n;++d)if(d!=i)neighbor[i]+=has(g,v^(1<<i),d);
        for(int j=0;j<i;++j)if(has(g,v^(1<<i),j)&&has(g,v^(1<<j),i)){
            conflict[i]|=1<<j;conflict[j]|=1<<i;
        }
    }
    int costs[128]={};std::vector<StarChoice> choices={{0,0,0}};
    for(int mask=1;mask<(1<<n);++mask){int i=std::countr_zero(unsigned(mask)),r=mask^(1<<i);
        if(costs[r]<0 || (conflict[i]&r))costs[mask]=-1;
        else{costs[mask]=costs[r]+neighbor[i];choices.push_back({bitcount(mask),costs[mask],unsigned(mask)});}
    }
    return choices;
}
Graph response_star(const Graph& g,int v,int dir){
    auto choices=star_choices(g,v);Score best={-1,-1};unsigned mask=0;int ties=0;
    for(auto [k,c,s]:choices){Score score={k,dir*c};if(score<best)continue;
        if(score>best)ties=0;
        ++ties;if(score==best && random_bits()%ties)continue;
        best=score;mask=s;
    }
    Graph h=g;for(int i=0;i<n;++i){Bits b=edge_bit(v,i);if((mask>>i)&1)h[i]|=b;else h[i]&=~b;}return h;
}
void print_result(const Graph& g,const std::string &prefix){
    auto [e,nd]=score(g);std::cout<<prefix<<" E "<<e<<" D "<<-nd<<" masks ";print_graph(g);std::cout<<std::endl;
}
#ifndef STAR_EMBED
int main(int argc,char**argv){
    n=argc>1?std::atoi(argv[1]):7;N=1<<n;const int rounds=argc>2?std::atoi(argv[2]):60;
    random_bits.seed(argc>3?std::atoi(argv[3]):100);const int source=argc>4?std::atoi(argv[4]):1;
    std::vector<Graph> seeds;
    if(n==7){std::ifstream input("research-resume/erdos86-pair-challenge/glue_seeds.log");std::string row;
        while(std::getline(input,row)){std::istringstream s(row);std::string type;s>>type;if(type!="candidate")continue;
            int pi,tr,e,D;s>>pi>>tr>>e>>D;Graph g{};for(int d=0;d<n;++d)s>>std::hex>>g[d];if(!valid(g)||score(g)!=Score(e,-D))std::abort();seeds.push_back(g);}
    }
    std::vector<int> centers(N);std::iota(centers.begin(),centers.end(),0);
    std::vector<std::pair<int,int>> pairs;for(int i=0;i<n;++i)for(int j=0;j<i;++j)pairs.emplace_back(i,j);
    std::map<int,int> histogram;int certified=0,unknown=0;
    for(int r=0;r<rounds;++r){Graph g=n==7?seeds.at(r%seeds.size()):seed(n==6 && r%2==0?1:2);
        // Perturb only square-free, edge-maximizing stars. Early ties maximize D to diversify initial positive seeds.
        if(source!=0){unsigned count=2+random_bits()%(N/3);for(unsigned k=0;k<count;++k){int v=random_bits()%N;g=response_star(g,v,1);} }
        bool complete=false;int capcount=0;int passes=0;auto ss=score(g);
        while(++passes<=25){bool improved=false;int skipped=0;
            std::shuffle(centers.begin(),centers.end(),random_bits);std::shuffle(pairs.begin(),pairs.end(),random_bits);
            // Rotate pair and vertex passes, avoiding a single forced descent order.
            bool first=random_bits()%2;
            for(int phase=0;phase<2;++phase){if(bool(phase)==first){for(int v:centers){Graph h=response_star(g,v,-1);if(score(h)>score(g)){g=h;improved=true;}}}
                else{for(auto [i,j]:pairs){PairSearch pair(g,i,j);Graph h{};if(!pair.best(g,h,true)){++skipped;continue;}if(score(h)>score(g)){g=h;improved=true;}}} }
            capcount+=skipped;if(!improved){complete=skipped==0;break;}
        }
        if(!valid(g))std::abort();auto [e,nd]=score(g);if(complete){++certified;++histogram[-nd];}else ++unknown;
        std::cout<<"run "<<r<<" startE "<<ss.first<<" startD "<<-ss.second<<" endE "<<e<<" endD "<<-nd<<" certified "<<complete<<" caps "<<capcount<<std::endl;
        if(complete && nd<0){print_result(g,"WITNESS");return 0;}
    }
    std::cout<<"summary n "<<n<<" runs "<<rounds<<" certified "<<certified<<" inconclusive "<<unknown<<" defects";
    for(auto [k,v]:histogram)std::cout<<' '<<k<<'/'<<v;std::cout<<std::endl;return 0;
}

#endif
