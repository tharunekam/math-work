// Reconstruct reverse unit propagation using only clauses and their chronological order.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

struct Engine {
    vector<vector<int>> clauses, watched;
    vector<int> values, reasons, trail;
    size_t next = 0;
    uint64_t dequeued=0, visits=0, scans=0, enqueued=0, assumptions=0;
    explicit Engine(int n): watched(2*n+2), values(n+1,-1), reasons(n+1,-1) {}
    int state(int l) const { return values[l/2]<0 ? -1 : int(values[l/2]==l%2); }
    void assign(int l, int why) {
        if(state(l)>=0) throw runtime_error("reassigned variable");
        values[l/2]=l%2; reasons[l/2]=why; trail.push_back(l); todo.push_back(l); ++enqueued;
    }
    vector<int> todo;
    int propagate() {
        while(!todo.empty()) {
            int stale=todo.back()^1;todo.pop_back();++dequeued;
            vector<int> old;swap(old,watched[stale]);
            // Storage is reversed: push_back corresponds to constructing List.cons.
            for(int j=int(old.size())-1;j>=0;--j){
                int id=old[j];auto& c=clauses[id];++visits;
                if(c.size()<2)continue;
                int a=c[0],b=c[1];
                if(a!=stale && b!=stale)continue;
                int other=a==stale?b:a;
                if(state(other)==1){watched[stale].push_back(id);continue;}
                size_t k=2;while(k<c.size()){++scans;if(state(c[k])!=0)break;++k;}
                if(k<c.size()){
                    int replacement=c[k];vector<int> row{other,replacement,stale};
                    for(size_t h=2;h<c.size();++h)if(h!=k)row.push_back(c[h]);
                    c=std::move(row);watched[replacement].push_back(id);continue;
                }
                watched[stale].push_back(id);
                if(state(other)==0){
                    watched[stale].insert(watched[stale].end(),old.begin(),old.begin()+j);
                    return id;
                }
                assign(other,id);
            }
        }
        return -1;
    }
    int add(vector<int> c) {
        int id=clauses.size(); clauses.push_back(c); auto &a=clauses.back();
        stable_partition(a.begin(),a.end(),[&](int l){return state(l)!=0;});
        int open=0; for(int l:a) if(state(l)!=0) ++open;
        if(a.size()>=2) { watched[a[0]].push_back(id); watched[a[1]].push_back(id); }
        if(!open) return id;
        if(open==1 && state(a[0])<0) assign(a[0],id);
        return propagate();
    }
    // Reverse-trail traversal recovers an ordered propagation explanation.
    vector<int> support(int fail,int omit=-1) const {
        vector<unsigned char> needed(values.size());
        for(int l:clauses.at(fail)) if(l/2!=omit) needed[l/2]=1;
        vector<int> ids;
        for(auto it=trail.rbegin(); it!=trail.rend(); ++it) if(needed[*it/2]) {
            int v=*it/2,id=reasons[v]; needed[v]=0;
            if(id<0) continue;
            ids.push_back(id);
            for(int l:clauses[id]) if(l/2!=v) needed[l/2]=1;
        }
        reverse(ids.begin(),ids.end()); ids.push_back(fail); return ids;
    }
    vector<int> check(const vector<int> &c) {
        size_t old=trail.size(); int fail=-1,omit=-1;
        for(int l:c) {
            ++assumptions;
            if(state(l)==1) {
                fail=reasons[l/2]; omit=l/2;
                if(fail<0) throw runtime_error("tautological row");
                break;
            }
            if(state(l)<0) assign(l^1,-1);
        }
        if(fail<0) fail=propagate();
        if(fail<0) throw runtime_error("clause is not RUP");
        auto ids=support(fail,omit);
        while(trail.size()>old) { int l=trail.back();trail.pop_back();values[l/2]=-1;reasons[l/2]=-1; }
        todo.clear();next=old; return ids;
    }
};

int main(int argc,char** argv) {
    int n,ni,nd; if(!(cin>>n>>ni>>nd)) return 2;
    Engine e(n); vector<vector<int>> deps;
    auto readrow=[]{
        int size;cin>>size;vector<int> row(size);
        for(int &l:row){cin>>l;l=2*abs(l)+int(l>0);} return row;
    };
    auto start=chrono::steady_clock::now();
    for(int i=0;i<ni;++i) if(e.add(readrow())>=0) throw runtime_error("initial unit conflict");
    uint64_t initVisits=e.visits,reasonCount=0;
    size_t initTrail=e.trail.size();
    int rootFail=-1; vector<int> terminal;
    for(int i=0;i<nd;++i) {
        auto c=readrow(); if(rootFail>=0) continue;
        auto d=e.check(c); reasonCount+=d.size(); deps.push_back(d);
        int fail=e.add(c);
        if(fail>=0) { rootFail=fail; terminal=e.support(fail); }
    }
    if(rootFail<0) throw runtime_error("no terminal contradiction");
    vector<unsigned char> used(ni+deps.size()); vector<int> work=terminal;
    while(!work.empty()) {
        int id=work.back(); work.pop_back(); if(used.at(id))continue; used[id]=1;
        if(id>=ni)work.insert(work.end(),deps[id-ni].begin(),deps[id-ni].end());
    }
    uint64_t src=0,der=0,refs=0;
    for(int j=0;j<int(used.size());++j) if(used[j]){
        if(j<ni)++src;else{++der;refs+=deps[j-ni].size();}
    }
    cerr<<"{\"learned_reconstructed\":"<<deps.size()<<",\"base_units_propagated\":"<<initTrail
        <<",\"initial_watch_visits\":"<<initVisits<<",\"total_watch_visits\":"<<e.visits
        <<",\"total_tail_literals_examined\":"<<e.scans<<",\"enqueues_including_assumptions\":"<<e.enqueued
        <<",\"assumption_literals_considered\":"<<e.assumptions<<",\"propagation_queue_pops\":"<<e.dequeued
        <<",\"generated_reason_refs\":"<<reasonCount<<",\"terminal_reachable_inputs\":"<<src
        <<",\"terminal_reachable_learned\":"<<der<<",\"terminal_reachable_refs\":"<<refs
        <<",\"native_seconds\":"<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"}\n";
    if(argc>1 && string(argv[1])=="--reasons"){
        for(unsigned j=0;j<deps.size();++j) {
            cout<<ni+j;for(int h:deps[j])cout<<' '<<h;cout<<'\n';
        }
        cout<<-1;for(int h:terminal)cout<<' '<<h;cout<<'\n';
    } else {
        for(unsigned j=0;j<used.size();++j)if(used[j])cout<<j<<' ';cout<<'\n';
    }
}
