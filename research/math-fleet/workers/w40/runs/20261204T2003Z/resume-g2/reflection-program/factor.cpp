// Trace the archived verifier's propagation exactly, place each required implication
// at its assignment's first tree node, and independently replay the resulting program.
#define main original_verify_main
#include "../reflection/verify_trees.cpp"
#undef main
#include <cstdint>
#include <set>
struct Step { int reason; bool needed=false; };
struct Node { int split=0, conflict=-1; vector<Step> steps; };
struct Program : Kernel {
    vector<Node> nodes;
    vector<pair<int,int>> at;
    size_t raw=0, marked=0;
    void explain_shared(int clause,int consequent,vector<char>&seen) {
        if(clause<0 || seen[clause]) return;
        seen[clause]=1; ++raw;
        for(int l:cs[clause]) if(l!=consequent) {
            if(values[abs(l)]!=-l) throw runtime_error("false antecedent missing");
            int r=reason[abs(l)];
            if(r<0)continue;
            auto [where,pos]=at[abs(l)];
            auto &step=nodes.at(where).steps.at(pos);
            if(step.reason!=r)throw runtime_error("assignment owner mismatch");
            if(!step.needed){step.needed=true;++marked;}
            explain_shared(r,-l,seen);
        }
    }
    void trace(size_t first,int initial=-1) {
        const int node=nodes.size();
        nodes.emplace_back();
        const int split=tree.at(cursor++);
        nodes[node].split=split;
        int c=initial>=0?initial:propagate();
        for(size_t j=first;j<trail.size();++j){
            int v=abs(trail[j]),r=reason[v];
            if(r<0)continue;
            at[v]={node,int(nodes[node].steps.size())}; nodes[node].steps.push_back({r});
        }
        if(!split){
            if(c<0)throw runtime_error("missing conflict");
            nodes[node].conflict=c;++leaves;
            vector<char> seen(cs.size());explain_shared(c,0,seen);
            return;
        }
        if(c>=0 || values.at(abs(split)))throw runtime_error("invalid split");
        size_t saved=trail.size();add(split,-1);trace(saved);undo(saved);add(-split,-1);trace(saved);undo(saved);
    }
    void replay_program() {
        const auto &node=nodes.at(cursor++);
        for(auto step:node.steps)if(step.needed){
            int unset=0,lit=0;
            for(int l:cs.at(step.reason)){
                int v=values.at(abs(l));
                if(v==l)throw runtime_error("model already satisfies unit reason");
                if(!v){++unset;lit=l;}
            }
            if(unset!=1 || !add(lit,-1))throw runtime_error("invalid shared reason");
        }
        if(!node.split) {
            for(int l:cs.at(node.conflict))
                if(values.at(abs(l))!=-l)throw runtime_error("terminal reason not conflicting");
            return;
        }
        if(values.at(abs(node.split)))throw runtime_error("unnecessary shared split");
        size_t saved=trail.size();
        add(node.split,-1);replay_program();undo(saved);
        add(-node.split,-1);replay_program();undo(saved);
    }
    void check_shared(const vector<int>&units){
        nodes.clear();trail.clear();values.assign(n+1,0);reason.assign(n+1,-1);
        at.assign(n+1,{-1,-1});
        raw=marked=head=cursor=leaves=0;
        for(int l:units)if(!add(l,-1))throw runtime_error("input contradiction");
        int c=-1;
        for(int i:fixed)if(!add(cs[i][0],i)){c=i;break;}
        trace(0,c);
        if(cursor!=tree.size())throw runtime_error("tree suffix");
        trail.clear();values.assign(n+1,0);head=cursor=0;
        for(int l:units)add(l,-1);
        replay_program();
        if(cursor!=nodes.size())throw runtime_error("program suffix");
    }
};
int main(int argc,char**argv) {
    if(argc!=6)return 2;
    try {
        Program k;k.read(argv[1]);ifstream assumptions(argv[2]),trees(argv[3]);ofstream out(argv[4]),stats(argv[5]);
        string line,tree;
        while(getline(assumptions,line)){
            if(!getline(trees,tree))throw runtime_error("missing tree");
            istringstream ai(line),ti(tree);string a,b,c,d;int x,y;ai>>a>>b;ti>>c>>d>>x>>y;
            if(a!=c||b!=d)throw runtime_error("tree/assumption mismatch");
            vector<int> units;for(int v;ai>>v;)units.push_back(v);
            k.tree.clear();for(int v;ti>>v;)k.tree.push_back(v);
            k.check_shared(units);
            size_t internal=0;
            out<<a<<' '<<b;
            for(const auto &node:k.nodes){
                size_t len=0;for(auto s:node.steps)len+=s.needed;
                if(node.split)internal+=len;
                out<<' '<<node.split<<' '<<len;
                for(auto s:node.steps)if(s.needed)out<<' '<<s.reason;
                if(!node.split)out<<' '<<node.conflict;
            }
            out<<'\n';
            stats<<a<<' '<<b<<' '<<k.leaves<<' '<<k.raw<<' '<<k.marked+k.leaves<<' '<<internal<<'\n';
        }
        if(getline(trees,tree))throw runtime_error("extra tree");
    } catch(const exception&e){cerr<<e.what()<<'\n';return 1;}
}
