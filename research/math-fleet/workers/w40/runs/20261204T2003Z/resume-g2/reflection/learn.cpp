// Postorder resolution with global reuse of previously certified clauses.
// Every learned clause is supplied with ordered reverse-unit-propagation justifications.
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
struct Learning {
    int vars=0,inputs=0; vector<vector<int>> clauses,just,occ;
    vector<int> reason,assignment,trail,tree;
    vector<size_t> stop;
    map<vector<int>,int> database;
    long long splits=0,conflicts=0,backjumps=0;
    static int idx(int l){return 2*abs(l)+(l>0);}
    void load(const char*cnf,const char*cert){
        ifstream f(cnf),t(cert);string line;
        while(getline(f,line)) {
            if(line.empty()||line[0]=='c')continue;
            istringstream in(line);
            if(line[0]=='p'){string p,k;in>>p>>k>>vars;continue;}
            clauses.emplace_back();for(int l;in>>l&&l;)clauses.back().push_back(l);
        }
        inputs=clauses.size(); just.resize(inputs);occ.resize(2*vars+2);
        reason.assign(vars+1,-1);assignment.assign(vars+1,0);
        for(int j=0;j<inputs;++j) {
            for(int l:clauses[j])occ[idx(l)].push_back(j);
            vector<int> key=clauses[j];sort(key.begin(),key.end());database[key]=j;
        }
        for(int l;t>>l;)tree.push_back(l);stop.resize(tree.size());
        for(size_t i=tree.size();i-->0;)stop[i]=!tree[i]?i+1:stop.at(stop.at(i+1));
        if(stop[0]!=tree.size())throw runtime_error("invalid tree");
    }
    int add_clause(vector<int> c, const vector<int>&proof){
        sort(c.begin(),c.end());c.erase(unique(c.begin(),c.end()),c.end());
        auto existing=database.find(c);if(existing!=database.end())return existing->second;
        const int i=clauses.size();database[c]=i;clauses.push_back(c);just.push_back(proof);
        for(int l:c)occ[idx(l)].push_back(i);
        return i;
    }
    void put(int l,int r){if(assignment[abs(l)])throw runtime_error("double assignment");assignment[abs(l)]=l;reason[abs(l)]=r;trail.push_back(l);}
    int unit(int c){
        int free=0,last=0;
        for(int l:clauses[c]) {
            int a=assignment[abs(l)];if(a==l)return -1;
            if(!a){++free;last=l;if(free>=2)return -1;}
        }
        if(!free)return c;
        put(last,c);return -1;
    }
    int closure(size_t q,size_t first){
        for(size_t i=first;i<clauses.size();++i){int c=unit(i);if(c>=0)return c;}
        while(q<trail.size()){
            int l=trail[q++];
            for(int i:occ[idx(-l)]){int c=unit(i);if(c>=0)return c;}
        }
        return -1;
    }
    int analyze(int conflict){
        ++conflicts;
        vector<char> seen(clauses.size());vector<int> cut,hints;
        function<void(int,int)> visit=[&](int c,int consequence){
            if(seen[c])return;seen[c]=1;
            for(int l:clauses[c])if(l!=consequence){
                if(assignment[abs(l)]!=-l)throw runtime_error("incorrect trail");
                int r=reason[abs(l)];
                if(r==-1)cut.push_back(l);else visit(r,-l);
            }
            hints.push_back(c);
        };
        visit(conflict,0);
        return add_clause(cut,hints);
    }
    void undo(size_t height){while(trail.size()>height){assignment[abs(trail.back())]=0;trail.pop_back();}}
    bool contains(int c,int l){return find(clauses[c].begin(),clauses[c].end(),l)!=clauses[c].end();}
    int walk(size_t i,size_t new_trail,size_t new_clause){
        int c=closure(new_trail,new_clause);
        if(c>=0)return analyze(c);
        int l=tree[i];if(!l)throw runtime_error("terminal did not propagate");
        if(int val=assignment.at(abs(l)))return walk(val==l?i+1:stop[i+1],trail.size(),clauses.size());
        ++splits;
        size_t depth=trail.size(), old=clauses.size();
        put(l,-1);int a=walk(i+1,depth,old);undo(depth);
        if(!contains(a,-l)){++backjumps;return a;}
        put(-l,-1);int b=walk(stop[i+1],depth,old);undo(depth);
        if(!contains(b,l)){++backjumps;return b;}
        vector<int> resolvent;
        for(int x:clauses[a])if(x!=-l)resolvent.push_back(x);
        for(int x:clauses[b])if(x!=l)resolvent.push_back(x);
        return add_clause(resolvent,{a,b});
    }
    void export_proof(int c,const char*dest){
        if(!clauses[c].empty())throw runtime_error("root must be empty");
        vector<char> needed(clauses.size());
        needed[c]=1;for(int i=c;i>=inputs;--i)if(needed[i])for(int j:just[i])needed[j]=1;
        ofstream out(dest);size_t clauses_kept=0,hints=0,literals=0;
        for(int i=inputs;i<=c;++i)if(needed[i]){
            out<<i+1;for(int l:clauses[i])out<<' '<<l;out<<" 0";
            for(int h:just[i])out<<' '<<h+1;
            out<<" 0\n";++clauses_kept;hints+=just[i].size();literals+=clauses[i].size();
        }
        cout<<"kept "<<clauses_kept<<" hint refs "<<hints<<" literals "<<literals<<" splits "<<splits<<" conflicts "<<conflicts<<" backjumps "<<backjumps<<'\n';
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 2;
    try{Learning k;k.load(argv[1],argv[2]);int c=k.walk(0,0,0);k.export_proof(c,argv[3]);}
    catch(const exception&e){cerr<<e.what()<<'\n';return 1;}
}
