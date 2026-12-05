// Greedily delete geometric rows while preserving a checked unit proof for every terminal world.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using std::vector;
struct Clause { std::array<int,4> literals{}; int width{}; };
struct Formula {
    vector<Clause> rows;
    vector<vector<int>> occurrences;
    vector<int> units, reasons, trail, used;
    vector<signed char> assigned;
    vector<unsigned char> alive, needed;
    explicit Formula(int n) : occurrences(2*n+2), reasons(n+1), assigned(n+1), needed(n+1) {}
    static int key(int lit){return 2*std::abs(lit)+(lit>0);}
    void enable(int j){
        alive.at(j)=true;
        const auto &r=rows.at(j);
        for(int k=0;k<r.width;k++)occurrences.at(key(r.literals[k])).push_back(j);
        if(r.width==1)units.push_back(j);
    }
    void reset(){
        for(int lit:trail){assigned[std::abs(lit)]=0;needed[std::abs(lit)]=0;}
        trail.clear();used.clear();
    }
    bool assign(int lit,int reason){
        const int var=std::abs(lit),val=lit>0?1:-1;
        if(assigned[var])return assigned[var]==val;
        assigned[var]=val;reasons[var]=reason;trail.push_back(lit);return true;
    }
    void mark(int j){
        used.push_back(j);
        const auto &r=rows[j];
        for(int k=0;k<r.width;k++)needed[std::abs(r.literals[k])]=true;
    }
    void explain(int conflict){
        mark(conflict);
        for(auto it=trail.rbegin();it!=trail.rend();++it){
            const int v=std::abs(*it);
            if(!needed[v]||reasons[v]<0)continue;
            mark(reasons[v]);needed[v]=false;
        }
        std::sort(used.begin(),used.end());
        used.erase(std::unique(used.begin(),used.end()),used.end());
    }
    bool close(const vector<int>&givens){
        reset();
        for(int lit:givens)if(!assign(lit,-1))return true;
        for(int j:units)if(alive[j]&&!assign(rows[j].literals[0],j)){explain(j);return true;}
        for(std::size_t head=0;head<trail.size();head++){
            for(int j:occurrences[key(-trail[head])]){
                if(!alive[j])continue;
                const auto &r=rows[j];int unset=0,last=0;bool sat=false;
                for(int k=0;k<r.width;k++){
                    int x=r.literals[k],v=assigned[std::abs(x)];
                    if(v && ((v>0)==(x>0))){sat=true;break;}
                    if(!v){last=x;if(++unset==2)break;}
                }
                if(sat||unset>1)continue;
                if(!unset){explain(j);return true;}
                if(!assign(last,j))throw std::runtime_error("invalid unit");
            }
        }
        return false;
    }
};
static int count(const vector<unsigned char>&flags){return std::accumulate(flags.begin(),flags.end(),0);}
int main(int argc,char**argv){
    if(argc!=6 && argc!=7)return 2;
    std::ifstream input(argv[1]),worldsFile(argv[2]),poolFile(argv[3]);std::string line;
    int n=0;
    while(std::getline(input,line)){
        if(line.rfind("p cnf ",0)==0){std::istringstream s(line.substr(6));s>>n;break;}
    }
    if(n!=1040)throw std::runtime_error("unexpected variables");
    Formula f(n);
    while(std::getline(input,line)){
        if(line.empty()||line[0]=='c')continue;
        Clause c;std::istringstream s(line);
        for(int l;s>>l&&l;){if(c.width==4)throw std::runtime_error("row width");c.literals[c.width++]=l;}
        f.rows.push_back(c);
    }
    f.alive.resize(f.rows.size());vector<int> initial;
    for(int j;poolFile>>j;){f.enable(j);initial.push_back(j);}
    vector<int> pairOf;vector<vector<int>> worlds, proofs, depends(f.rows.size());vector<int> freq(f.rows.size());
    while(std::getline(worldsFile,line)){
        vector<int> seed;std::istringstream s(line);int pair;s>>pair;pairOf.push_back(pair);
        for(int l;s>>l;)seed.push_back(l);
        worlds.push_back(std::move(seed));
    }
    if(worlds.size()!=17329)throw std::runtime_error("world count");
    proofs.resize(worlds.size());long calls=0,hadToRestore=0,visits=0;
    auto replace=[&](int w,const vector<int>&rs){
        auto &old=proofs[w];
        for(int j:old)--freq[j];
        for(int j:rs){++freq[j];if(!std::binary_search(old.begin(),old.end(),j))depends[j].push_back(w);}
        old=rs;
    };
    auto dump=[&](){
        std::ofstream out(argv[4]);for(int j:initial)if(f.alive[j])out<<j<<' ';out<<'\n';
        std::ofstream summary(argv[5]);
        summary<<"{\n  \"original_rows\": "<<initial.size()<<",\n  \"retained_rows\": "<<count(f.alive)
               <<",\n  \"worlds\": "<<worlds.size()<<",\n  \"unit_proof_trials\": "<<calls
               <<",\n  \"failed_deletion_trials\": "<<hadToRestore<<",\n  \"checked_candidates\": "<<visits<<",\n  \"current_proof_rows\": "<<std::accumulate(freq.begin(),freq.end(),0LL)<<"\n}\n";
    };
    for(std::size_t w=0;w<worlds.size();w++){
        ++calls;if(!f.close(worlds[w]))throw std::runtime_error("initial world is open");replace(w,f.used);
    }
    for(int j:initial)if(!freq[j])f.alive[j]=false;
    std::cerr<<"Initial dependency slice "<<count(f.alive)<<" rows\n";dump();
    vector<int> order=initial;
    std::sort(order.begin(),order.end(),[&](int a,int b){return freq[a]<freq[b]||(freq[a]==freq[b]&&a>b);});
    for(int candidate:order){
        if(!f.alive[candidate])continue;
        ++visits;f.alive[candidate]=false;bool works=true;
        for(int w:depends[candidate]){
            const auto &proof=proofs[w];
            if(!std::binary_search(proof.begin(),proof.end(),candidate))continue;
            ++calls;
            if(!f.close(worlds[w])){works=false;break;}
            replace(w,f.used);
        }
        if(!works){f.alive[candidate]=true;++hadToRestore;}
        if(visits%500==0){std::cerr<<visits<<" candidates, "<<count(f.alive)<<" active, "<<calls<<" worlds checked\n";dump();}
    }
    for(std::size_t w=0;w<worlds.size();w++){
        ++calls;if(!f.close(worlds[w]))throw std::runtime_error("final world is open");replace(w,f.used);
    }
    if(argc==7){
        vector<vector<int>> pairRows(1899);
        for(std::size_t w=0;w<worlds.size();++w){
            auto &rs=pairRows.at(pairOf[w]);
            rs.insert(rs.end(),proofs[w].begin(),proofs[w].end());
        }
        std::ofstream groups(argv[6]);
        for(auto &rs:pairRows){
            std::sort(rs.begin(),rs.end());rs.erase(std::unique(rs.begin(),rs.end()),rs.end());
            for(int j:rs)groups<<j<<' ';
            groups<<'\n';
        }
    }
    dump();std::cout<<count(f.alive)<<" rows suffice for all "<<worlds.size()<<" worlds\n";
}
