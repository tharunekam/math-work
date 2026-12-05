// Replay the original trees by deterministic unit propagation over encoded group cores.
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
struct Bundle { vector<vector<int>> occurrence; vector<int> fixed; };
struct Engine {
    vector<vector<int>> clauses;
    vector<Bundle> bundles;
    vector<int> values,trail,tree,units;
    size_t head=0,cur=0,leaves=0,branches=0,assignments=0,checks=0,literals=0;
    int n=0;
    static int id(int l){return abs(l)*2+(l>0);}
    void read_cnf(const string& path){
        ifstream f(path);string line;
        while(getline(f,line)){
            if(line.empty()||line[0]=='c')continue;
            istringstream in(line);
            if(line[0]=='p'){string tag,kind;in>>tag>>kind>>n;continue;}
            vector<int> row;for(int x;in>>x&&x;)row.push_back(x);clauses.push_back(row);
        }
        if(!n)throw runtime_error("missing formula");
    }
    void read_groups(const string& path){
        ifstream f(path);string line;
        while(getline(f,line)){
            istringstream in(line);Bundle b;b.occurrence.resize(2*n+2);
            for(int i;in>>i;){
                for(int l:clauses.at(i))b.occurrence[id(l)].push_back(i);
                if(clauses[i].size()==1)b.fixed.push_back(clauses[i][0]);
            }
            bundles.push_back(move(b));
        }
    }
    bool add(int l){
        int& v=values.at(abs(l));if(v)return v==l;
        v=l;trail.push_back(l);++assignments;return true;
    }
    void undo(size_t n){
        while(trail.size()>n){values[abs(trail.back())]=0;trail.pop_back();}
        head=n;
    }
    bool up(const Bundle& b){
        while(head<trail.size()){
            int x=trail[head++];
            for(int i:b.occurrence[id(-x)]){
                ++checks;bool sat=false;int un=0,remain=0;
                for(int l:clauses[i]){
                    ++literals;int v=values[abs(l)];
                    if(v==l){sat=true;break;}
                    if(!v){remain=l;if(++un>=2)break;}
                }
                if(!sat&&un<2&&(!un||!add(remain)))return false;
            }
        }
        return true;
    }
    void visit(const Bundle& b,bool viable){
        int x=tree.at(cur++);bool open=viable&&up(b);
        if(!x){if(open)throw runtime_error("unclosed leaf");++leaves;return;}
        if(!open||values.at(abs(x)))throw runtime_error("unexpected forced split");
        ++branches;size_t pre=trail.size();
        visit(b,add(x));undo(pre);visit(b,add(-x));undo(pre);
    }
    void check(const Bundle& b){
        values.assign(n+1,0);head=cur=0;trail.clear();
        for(int x:units)if(!add(x))throw runtime_error("inconsistent assumptions");
        bool open=true;for(int x:b.fixed)if(!add(x)){open=false;break;}
        visit(b,open);if(cur!=tree.size())throw runtime_error("trailing tokens");
    }
};
int main(int argc,char**argv){
    if(argc!=6)return 2;
    try {
        auto start=chrono::steady_clock::now();Engine e;e.read_cnf(argv[1]);e.read_groups(argv[4]);
        ifstream assumptions(argv[2]),trees(argv[3]),groups(argv[5]);string a,t;int g;
        size_t pairs=0;
        while(getline(assumptions,a)){
            if(!getline(trees,t)||!(groups>>g))throw runtime_error("short data");
            istringstream ai(a),ti(t);string n,m,n2,m2;int f,h;
            ai>>n>>m;ti>>n2>>m2>>f>>h;if(n!=n2||m!=m2)throw runtime_error("mismatched key");
            e.units.clear();e.tree.clear();for(int x;ai>>x;)e.units.push_back(x);for(int x;ti>>x;)e.tree.push_back(x);
            e.check(e.bundles.at(g));++pairs;
        }
        if(getline(trees,t)||(groups>>g))throw runtime_error("trailing cases");
        double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
        cout<<"{\"groups\":"<<e.bundles.size()<<",\"pairs\":"<<pairs<<",\"splits\":"<<e.branches
            <<",\"conflicts\":"<<e.leaves<<",\"assignments\":"<<e.assignments<<",\"clause_checks\":"<<e.checks
            <<",\"literal_visits\":"<<e.literals<<",\"seconds\":"<<sec<<"}\n";
    } catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
}
