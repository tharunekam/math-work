// Independently verify every restricted tree using literal occurrences and derive a per-pair clause core.
#include <algorithm>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
struct Kernel {
    int n=0;
    vector<vector<int>> cs,occ;
    vector<int> fixed,trail,values,reason,tree,core;
    size_t cursor=0,head=0,leaves=0,uses=0;
    static int id(int l){return 2*abs(l)+(l>0);}
    void read(const char *path) {
        ifstream f(path);string line;
        while(getline(f,line)){
            if(line.empty()||line[0]=='c')continue;
            istringstream in(line);
            if(line[0]=='p'){string p,k;in>>p>>k>>n;continue;}
            cs.emplace_back();for(int l;in>>l&&l;)cs.back().push_back(l);
        }
        if(!n)throw runtime_error("empty input");
        occ.resize(2*n+2);
        for(int i=0;i<int(cs.size());++i){
            for(int l:cs[i])occ[id(l)].push_back(i);
            if(cs[i].size()==1) fixed.push_back(i);
        }
    }
    bool add(int l,int why){
        int &v=values[abs(l)];
        if(v)return v==l;
        v=l;reason[abs(l)]=why;trail.push_back(l);return true;
    }
    int propagate(){
        while(head<trail.size()){
            int l=trail[head++];
            for(int i:occ[id(-l)]){
                int unassigned=0,last=0;bool satisfied=false;
                for(int k:cs[i]){
                    int v=values[abs(k)];
                    if(v==k){satisfied=true;break;}
                    if(!v){++unassigned;last=k;}
                }
                if(satisfied||unassigned>=2)continue;
                if(!unassigned)return i;
                if(!add(last,i))throw runtime_error("inconsistent propagation");
            }
        }
        return -1;
    }
    void explain(int c,int consequence,vector<char>&seen){
        if(c<0||seen[c])return;
        seen[c]=1;core[c]=1;++uses;
        for(int l:cs[c])if(l!=consequence){
            if(values[abs(l)]!=-l)throw runtime_error("invalid implication");
            explain(reason[abs(l)],-l,seen);
        }
    }
    void undo(size_t saved){
        while(trail.size()>saved){values[abs(trail.back())]=0;trail.pop_back();}
        head=saved;
    }
    void visit(int initial=-1){
        int l=tree.at(cursor++);
        int conflict=initial>=0?initial:propagate();
        if(!l){
            if(conflict<0)throw runtime_error("unjustified terminal");
            ++leaves;vector<char> seen(cs.size());explain(conflict,0,seen);return;
        }
        if(conflict>=0||abs(l)>n||values[abs(l)])throw runtime_error("invalid decision");
        auto saved=trail.size();add(l,-1);visit();undo(saved);add(-l,-1);visit();undo(saved);
    }
    void check(const vector<int>& units) {
        head=cursor=leaves=uses=0;trail.clear();values.assign(n+1,0);reason.assign(n+1,-1);core.assign(cs.size(),0);
        for(int l:units)if(!add(l,-1))throw runtime_error("contradictory pair inputs");
        int conflict=-1;
        for(int c:fixed)if(!add(cs[c][0],c)){conflict=c;break;}
        visit(conflict);
        if(cursor!=tree.size())throw runtime_error("trailing decision data");
    }
};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    try {
        Kernel k;k.read(argv[1]);ifstream a(argv[2]),t(argv[3]);ofstream out(argv[4]);string s,b;
        while(getline(a,s)){
            if(!getline(t,b))throw runtime_error("missing tree");
            string n,m,u,v;int first,second;istringstream assumptions(s),nodes(b);assumptions>>n>>m;nodes>>u>>v>>first>>second;
            if(n!=u||m!=v)throw runtime_error("mismatched pairs");
            vector<int> units;for(int l;assumptions>>l;)units.push_back(l);
            k.tree.clear();for(int l;nodes>>l;)k.tree.push_back(l);
            k.check(units);out<<n<<' '<<m<<' '<<k.leaves<<' '<<k.uses;
            for(int c=0;c<int(k.core.size());++c)if(k.core[c])out<<' '<<c;
            out<<'\n';
        }
        if(getline(t,b))throw runtime_error("extra pair");
    } catch(const exception&e){cerr<<e.what()<<'\n';return 1;}
}
