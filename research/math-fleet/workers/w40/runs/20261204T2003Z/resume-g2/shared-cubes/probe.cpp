// Derive units shared by every reflected pair that contains a given geometric cube.
// Each emitted trail consists of original zero-based DIMACS row identifiers and signed literals.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <vector>
struct Row { std::array<int,4> xs{}; int size=0; };
struct Entry { int lit, reason; };
class Formula {
    static int key(int x) { return 2*std::abs(x)+(x>0); }
    std::vector<std::vector<int>> occurrences;
    std::vector<int> signs;
    std::size_t cursor=0;
public:
    std::vector<Row> rows;
    std::vector<int> units;
    std::vector<Entry> trail;
    explicit Formula(int n): occurrences(2*n+2), signs(n+1) {}
    int variables() const {return signs.size()-1;}
    bool known(int x) const {return signs[std::abs(x)]!=0;}
    bool assign(int x,int reason){
        const int v=std::abs(x), val=x>0?1:-1;
        if(signs[v])return signs[v]==val;
        signs[v]=val; trail.push_back({x,reason});return true;
    }
    void rewind(std::size_t keep){
        while(trail.size()>keep){signs[std::abs(trail.back().lit)]=0;trail.pop_back();}
        cursor=keep;
    }
    void add(Row r){
        const int id=rows.size();
        for(int j=0;j<r.size;j++)occurrences[key(r.xs[j])].push_back(id);
        if(r.size==1)units.push_back(id);
        rows.push_back(r);
    }
    int propagate(){
        while(cursor<trail.size()){
            const int literal=trail[cursor++].lit;
            for(int i:occurrences[key(-literal)]){
                const auto &r=rows[i];int left=0,last=0;bool satisfied=false;
                for(int j=0;j<r.size;j++){
                    int x=r.xs[j],val=signs[std::abs(x)];
                    if(val && ((val>0)==(x>0))){satisfied=true;break;}
                    if(!val){last=x;if(++left==2)break;}
                }
                if(satisfied||left>=2)continue;
                if(left==0)return i;
                assign(last,i);
            }
        }
        return -1;
    }
    // Only retain steps needed to falsify the final conflict row.
    void witness(std::ostream &out,std::size_t base,int conflict) const {
        std::vector<bool> needed(signs.size());
        auto mark=[&](int r){for(int j=0;j<rows[r].size;j++)needed[std::abs(rows[r].xs[j])]=true;};
        mark(conflict);std::vector<int> used;
        for(std::size_t j=trail.size();j>base;j--){
            Entry e=trail[j-1];int v=std::abs(e.lit);
            if(!needed[v]||e.reason<0)continue;
            used.push_back(e.reason);mark(e.reason);needed[v]=false;
        }
        for(auto it=used.rbegin();it!=used.rend();++it)out<<' '<<*it;
        out<<' '<<conflict<<'\n';
    }
};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    std::ifstream in(argv[1]),cubes(argv[2]); std::ofstream out(argv[3]);std::string line;
    int epochs=std::stoi(argv[4]),n=0;
    while(std::getline(in,line)){if(line.rfind("p cnf ",0)==0){std::istringstream s(line.substr(6));s>>n;break;}}
    if(!n)throw std::runtime_error("missing DIMACS header");
    Formula f(n);
    while(std::getline(in,line)){
        if(line.empty()||line[0]=='c')continue;
        std::istringstream s(line);Row r;
        for(int x;s>>x&&x;){if(r.size==4)throw std::runtime_error("unexpected arity");r.xs[r.size++]=x;}
        if(!r.size)throw std::runtime_error("unexpected empty row");f.add(r);
    }
    while(std::getline(cubes,line)){
        std::istringstream inputs(line);std::string label;inputs>>label;f.rewind(0);out<<"C "<<label;
        for(int x;inputs>>x;){if(!f.assign(x,-1))throw std::runtime_error("inconsistent starting cube");out<<' '<<x;}
        out<<'\n';std::size_t given=f.trail.size();
        for(int i:f.units)if(!f.assign(f.rows[i].xs[0],i))throw std::runtime_error("opposite global seed");
        auto record=[&](std::size_t first){for(std::size_t j=first;j<f.trail.size();j++)out<<"U "<<f.trail[j].lit<<' '<<f.trail[j].reason<<'\n';};
        int conflict=f.propagate();record(given);
        for(int epoch=0;conflict<0&&epoch<epochs;epoch++){
            bool progress=false;
            for(int v=1;v<=f.variables();v++){
                if(f.known(v))continue;
                const auto keep=f.trail.size();
                for(int s:{v,-v}){
                    f.assign(s,-1);const int refuted=f.propagate();
                    if(refuted<0){f.rewind(keep);continue;}
                    out<<"F "<<-s;f.witness(out,keep,refuted);f.rewind(keep);
                    f.assign(-s,-1);conflict=f.propagate();record(keep+1);progress=true;break;
                }
                if(conflict>=0)break;
            }
            if(!progress)break;
        }
        if(conflict>=0)out<<"X "<<conflict<<'\n';
        out<<"E\n";out.flush();
    }
}
