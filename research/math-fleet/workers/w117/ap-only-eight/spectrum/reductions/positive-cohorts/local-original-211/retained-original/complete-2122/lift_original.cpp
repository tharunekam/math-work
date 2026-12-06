#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Row = std::vector<int>;
struct Parent { int row=0; uint64_t assumptions=0; };

static std::pair<Row,Row> strict_minimize(const std::vector<Row>& db,const Row& target,const Row& prior) {
    std::array<int8_t,279> color{};
    std::array<int,279> reason{};
    Row trail;
    for(int x:target) color.at(std::abs(x))=x>0?-1:1;
    for(int h:prior) {
        const auto& c=db.at(h);
        bool sat=false;
        int free=0,unit=0;
        for(int x:c) {
            int s=color.at(std::abs(x))*(x>0?1:-1);
            if(s>0) { sat=true; break; }
            if(s==0) { ++free; unit=x; }
        }
        if(sat) continue;
        if(free>1) throw std::runtime_error("original lifted hint is not unit");
        if(free==1) {
            color[std::abs(unit)]=unit>0?1:-1;
            reason[std::abs(unit)]=h;
            trail.push_back(unit);
            continue;
        }
        std::array<bool,279> needed{};
        for(int x:c) needed[std::abs(x)]=true;
        Row used;
        for(auto it=trail.rbegin();it!=trail.rend();++it) {
            int x=*it;
            if(!needed[std::abs(x)])continue;
            int k=reason[std::abs(x)];used.push_back(k);
            for(int y:db[k]) if(y!=x)needed[std::abs(y)]=true;
        }
        std::reverse(used.begin(),used.end());used.push_back(h);
        Row small;
        for(int x:target)if(needed[std::abs(x)])small.push_back(x);
        return {std::move(small),std::move(used)};
    }
    throw std::runtime_error("original lifted hints do not reach conflict");
}
static void emit(std::ostream& out,const Row& row) {for(int x:row)out<<x<<' ';out<<0;}
int main(int argc,char** argv) {
    if(argc<7) throw std::runtime_error("use source.cnf conditional.lrat out.lrat out.cnf limit guard...");
    std::ifstream formula(argv[1]),proof(argv[2]);
    std::ofstream output(argv[3]),learned(argv[4]);
    const int limit=std::atoi(argv[5]);
    Row guard;
    for(int j=6;j<argc;j++)guard.push_back(std::atoi(argv[j]));
    if(guard.size()>63) throw std::runtime_error("guard mask exceeds 63 literals");
    std::vector<Row> db(1);
    std::vector<Parent> maps(1);
    std::string line;
    std::getline(formula,line);
    if(line!="p cnf 278 21602")throw std::runtime_error("wrong original header");
    while(std::getline(formula,line)) {
        std::istringstream s(line);int x;Row row;
        while(s>>x && x)row.push_back(x);
        if(row.empty())throw std::runtime_error("empty original row");
        maps.push_back({int(db.size()),0});
        db.push_back(std::move(row));
    }
    if(db.size()!=21603)throw std::runtime_error("wrong input row count");
    for(size_t j=0;j<guard.size();++j)maps.push_back({0,UINT64_C(1)<<j});
    int count=0,emitted=0,skipped=0;
    uint64_t hint_count=0;
    while(std::getline(proof,line)) {
        std::istringstream s(line);
        int id;std::string a;
        if(!(s>>id>>a))continue;
        if(a=="d")continue;
        if(limit && count>=limit)break;
        int x=std::stoi(a);Row old;
        while(x) {old.push_back(x);if(!(s>>x))throw std::runtime_error("missing clause terminator");}
        uint64_t dep=0; Row hints;
        while(s>>x && x) {
            if(x<=0 || x>=id)throw std::runtime_error("nonpositive source hint");
            const auto& p=maps.at(x);
            dep|=p.assumptions;
            if(p.row)hints.push_back(p.row);
        }
        ++count;
        if(maps.size()>size_t(id))throw std::runtime_error("nonmonotone proof");
        maps.resize(id);
        Row candidate=old;std::array<int8_t,279> signs{};
        bool taut=false;
        for(int k:old) {
            auto &c=signs[std::abs(k)];int v=k>0?1:-1;
            if(c && c!=v)taut=true;
            c=v;
        }
        for(size_t j=0;j<guard.size();++j)if((dep>>j)&1) {
            int k=-guard[j],v=k>0?1:-1;auto &c=signs[std::abs(k)];
            if(c && c!=v)taut=true;
            if(!c)candidate.push_back(k);
            c=v;
        }
        if(taut){maps.push_back({0,dep});++skipped;continue;}
        try {
            auto [row,actual]=strict_minimize(db,candidate,hints);
            auto [twice,check]=strict_minimize(db,row,actual);
            if(twice!=row||check!=actual)throw std::runtime_error("independent trimmed replay mismatch");
            uint64_t support=0;
            for(size_t j=0;j<guard.size();++j) {
                int k=-guard[j];
                if(std::find(row.begin(),row.end(),k)!=row.end() && std::find(old.begin(),old.end(),k)==old.end()) support|=UINT64_C(1)<<j;
            }
            int new_id=db.size();
            maps.push_back({new_id,support});
            output<<new_id<<' ';emit(output,row);output<<' ';emit(output,actual);output<<'\n';
            emit(learned,row);learned<<'\n';
            hint_count+=actual.size();++emitted;
            db.push_back(std::move(row));
        } catch(const std::exception& e) {
            std::cerr<<"at conditional source addition "<<id<<": "<<e.what()<<"\n";return 1;
        }
    }
    std::cout<<"scoped "<<count<<" lifted "<<emitted<<" tautologies "<<skipped<<" checked_hints "<<hint_count<<"\n";
}
