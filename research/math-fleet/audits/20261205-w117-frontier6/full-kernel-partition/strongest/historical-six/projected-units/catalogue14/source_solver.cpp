// Prove monotonically stronger global clauses against the original 278-variable CNF.
// Input and output addition lines are signed DIMACS literals, zero, positive ordered hints, zero.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using Row = std::vector<int>;
struct Clause { Row literals; int first=0, second=1; };
struct State {
    std::array<int,279> value{}, reason{}, queue{};
    int length=0, head=0, conflict=-1;
    int eval(int l) const {return l>0?value[l]:-value[-l];}
    void assign(int l,int r) {
        int v=std::abs(l),sign=l>0?1:-1;
        if(value[v]==sign)return;
        if(value[v]==-sign){assert(r>=0);conflict=r;return;}
        value[v]=sign;reason[v]=r;queue[length++]=l;
    }
};
class Original {
    std::vector<Clause> db;
    std::array<Row,557> watched;
    Row units, positive;
    std::set<Row> learnt;
    std::ofstream output;
    long visits=0,limit=0;
    int added=0, globalConflict=-1;
    State propagate(const Row& assumptions) {
        State s;
        if(globalConflict>=0){s.conflict=globalConflict;return s;}
        for(int l:assumptions){assert(!s.value[std::abs(l)]);s.assign(l,-1);}
        for(int i:units) {s.assign(db[i].literals[0],i);if(s.conflict>=0)return s;}
        while(s.head<s.length&&s.conflict<0){
            int falseLit=-s.queue[s.head++];auto &bucket=watched[falseLit+278];
            for(size_t j=0;j<bucket.size();){
                int i=bucket[j];auto &c=db[i];
                int *w=c.literals[c.first]==falseLit?&c.first:&c.second;
                assert(c.literals[*w]==falseLit);
                int other=w==&c.first?c.second:c.first;
                if(s.eval(c.literals[other])>0){++j;continue;}
                int newPos=-1;
                for(int k=0;k<(int)c.literals.size();++k)if(k!=other&&s.eval(c.literals[k])>=0){newPos=k;break;}
                if(newPos>=0) {
                    *w=newPos;watched[c.literals[newPos]+278].push_back(i);
                    bucket[j]=bucket.back();bucket.pop_back();continue;
                }
                s.assign(c.literals[other],i);
                if(s.conflict>=0)break;
                ++j;
            }
        }return s;
    }
    void addBase(Row c) {
        int i=db.size();db.push_back({std::move(c),0,1});auto &r=db[i].literals;
        if(r.empty()){globalConflict=i;return;}
        if(r.size()==1){units.push_back(i);return;}
        watched[r[0]+278].push_back(i);watched[r[1]+278].push_back(i);
    }
    void replay(const Row& c,const Row& hints)const{
        State s;for(int l:c){assert(!s.value[std::abs(l)]);s.assign(-l,-1);}
        for(size_t j=0;j<hints.size();j++){
            int i=hints[j]-1;assert(i>=0&&i<(int)db.size());int free=0,last=0;
            for(int l:db[i].literals){int value=s.eval(l);assert(value<=0);if(!value){free++;last=l;}}
            if(!free){assert(j+1==hints.size());return;}
            assert(free==1&&j+1<hints.size());s.assign(last,i);
        }throw std::runtime_error("no final source conflict");
    }
    void explain(const State& s,int cid,int implied,std::set<int>& decisions,std::set<int>& visited,Row& hints) {
        if(!visited.insert(cid).second)return;
        for(int l:db[cid].literals)if(l!=implied) {
            assert(s.eval(l)<0);int parent=s.reason[std::abs(l)];
            if(parent<0)decisions.insert(l);else explain(s,parent,-l,decisions,visited,hints);
        }
        hints.push_back(cid+1);
    }
    bool learn(const State& s) {
        if(s.conflict<0)return false;
        std::set<int> decisions,visited;Row hints;
        explain(s,s.conflict,0,decisions,visited,hints);
        Row clause(decisions.begin(),decisions.end());
        replay(clause,hints);
        if(learnt.insert(clause).second){
            for(int l:clause)output<<l<<' ';
            output<<"0 ";
            for(int i:hints)output<<i<<' ';
            output<<"0\n";
            ++added;addBase(std::move(clause));
        }return true;
    }
    bool search(Row& guard) {
        if(++visits>limit)return false;
        auto s=propagate(guard);if(learn(s))return true;
        std::array<int,279> weight{};int minlen=279;
        for(int i:positive){
            const Row& row=db[i].literals;int width=0;bool sat=false;
            for(int l:row){if(s.value[l]>0){sat=true;break;}if(!s.value[l])++width;}
            if(sat||width>minlen)continue;
            assert(width>=2);
            if(width<minlen){weight.fill(0);minlen=width;}
            for(int l:row)if(!s.value[l])weight[l]++;
        }
        int pivot=0;for(int l=1;l<=278;l++)if(weight[l]&&weight[l]>=weight[pivot])pivot=l;
        if(!pivot)return false;
        guard.push_back(pivot);bool pos=search(guard);guard.pop_back();if(!pos)return false;
        if(learn(propagate(guard)))return true;
        guard.push_back(-pivot);bool neg=search(guard);guard.pop_back();if(!neg)return false;
        bool ok=learn(propagate(guard));assert(ok);return true;
    }
    static Row part(std::istream& f) {
        Row row;int l;while(f>>l&&l)row.push_back(l);return row;
    }
public:
    Original(const std::string& formula,const std::string& seed,const std::string& out):output(out){
        std::ifstream f(formula);std::string header;std::getline(f,header);assert(header=="p cnf 278 21602");
        for(int i=0;i<21602;i++){auto row=part(f);if(row.front()>0){for(int l:row)assert(l>0);positive.push_back(i);}addBase(std::move(row));}
        assert(positive.size()==2279);std::ifstream prev(seed);std::string line;
        while(std::getline(prev,line)){std::istringstream q(line);auto c=part(q),h=part(q);replay(c,h);Row key=c;std::sort(key.begin(),key.end());assert(learnt.insert(key).second);addBase(std::move(c));}
    }
    void addProjectionFile(const std::string& file) {
        std::ifstream f(file);
        if(!f)throw std::runtime_error("missing clause file");
        std::string line;
        while(std::getline(f,line)){
            if(line.empty()||line[0]=='p'||line[0]=='c')continue;
            std::istringstream in(line);
            addBase(part(in));
        }
    }
    void snapshot(const std::string& file,const std::string& target) {
        std::ifstream f(file);std::ofstream out(target);
        if(!f||!out)throw std::runtime_error("missing guard file");
        std::string line;
        while(std::getline(f,line)){
            std::istringstream in(line);int id;in>>id;
            auto s=propagate(part(in));out<<id<<' '<<(s.conflict>=0?1:0);
            if(s.conflict<0)for(int i=1;i<=278;++i)if(s.value[i])out<<' '<<i*s.value[i];
            out<<" 0\n";
        }
    }
    void process(const std::string& file,long perGoal){
        std::ifstream q(file);std::string line;
        while(std::getline(q,line)){
            std::istringstream stream(line);int id;stream>>id;auto assumptions=part(stream);
            long from=visits;int n=added;limit=visits+perGoal;bool ok=search(assumptions);
            State st=propagate(assumptions);
            std::cout<<id<<" "<<ok<<" "<<visits-from<<" "<<added-n<<" ";
            if(st.conflict>=0){std::set<int>dec,was;Row hints;explain(st,st.conflict,0,dec,was,hints);for(int l:dec)std::cout<<l<<" ";}
            std::cout<<"0"<<std::endl;output.flush();
        }
    }
};
int main(int argc,char**argv){
    if(argc>=6&&std::string(argv[1])=="--census"){
        Original solver(argv[2],"/dev/null","/dev/null");
        for(int i=5;i<argc;++i)solver.addProjectionFile(argv[i]);
        solver.snapshot(argv[3],argv[4]);return 0;
    }
    if(argc!=6)return 2;
    Original solver(argv[1],argv[2],argv[4]);solver.process(argv[3],std::atol(argv[5]));
}
