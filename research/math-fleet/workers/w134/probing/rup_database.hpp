#pragma once
// Recover a RUP chain using only the earliest possible prefix of the verified database.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <vector>

struct Database {
    std::vector<std::vector<int>> clauses;
    std::vector<std::vector<int>> watchers;
    std::vector<int> units;
    std::vector<int> assignment;
    std::vector<int> cause;
    std::vector<int> trail;
    std::vector<int> stamp;
    int epoch = 0;

    Database(int variables): watchers(2*variables+2), assignment(variables+1), cause(variables+1) {}
    static int key(int lit) { return 2*std::abs(lit)+(lit>0); }
    int value(int lit) const { return assignment[std::abs(lit)]*(lit>0?1:-1); }
    void add(std::vector<int> row) {
        int idx=static_cast<int>(clauses.size());
        clauses.push_back(std::move(row)); stamp.push_back(0);
        auto &c=clauses.back();
        if(c.size()==1) units.push_back(idx);
        if(c.size()>1) { watchers[key(c[0])].push_back(idx); watchers[key(c[1])].push_back(idx); }
    }
    bool assign(int lit,int why) {
        if(value(lit)!=0) return value(lit)>0;
        assignment[std::abs(lit)]=lit>0?1:-1;
        cause[std::abs(lit)]=why;
        trail.push_back(lit);
        return true;
    }
    int propagate(const std::vector<int> &claim,int bound) {
        for(int lit:trail) assignment[std::abs(lit)]=0;
        trail.clear();
        for(int lit:claim) if(!assign(-lit,-1)) throw std::logic_error("tautological goal");
        for(int j:units) {
            if(j>=bound) break;
            if(!assign(clauses[j][0],j)) return j;
        }
        for(size_t i=0;i<trail.size();++i) {
            int falsified=-trail[i];
            auto &watch=watchers[key(falsified)];
            for(size_t k=0;k<watch.size();) {
                int j=watch[k];
                if(j>=bound) { ++k;continue; }
                auto &c=clauses[j];
                if(c[0]==falsified) std::swap(c[0],c[1]);
                if(value(c[0])>0) { ++k;continue; }
                auto it=std::find_if(c.begin()+2,c.end(),[&](int l){return value(l)>=0;});
                if(it!=c.end()) {
                    std::swap(c[1],*it);
                    watchers[key(c[1])].push_back(j);
                    watch[k]=watch.back();watch.pop_back();
                    continue;
                }
                if(!assign(c[0],j)) return j;
                ++k;
            }
        }
        return -1;
    }
    std::vector<int> trace(int conflict) {
        ++epoch;
        stamp[conflict]=epoch;
        std::vector<int> stack{conflict};
        while(!stack.empty()) {
            int j=stack.back();stack.pop_back();
            for(int v:clauses[j]) {
                int parent=cause[std::abs(v)];
                if(value(v)<0 && parent>=0 && stamp[parent]!=epoch) {
                    stamp[parent]=epoch;stack.push_back(parent);
                }
            }
        }
        std::vector<int> hints;
        for(int lit:trail) {
            int j=cause[std::abs(lit)];
            if(j!=conflict && j>=0 && stamp[j]==epoch) hints.push_back(j);
        }
        hints.push_back(conflict);
        return hints;
    }
};

