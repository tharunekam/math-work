// Directed chain components are paths. With single-use endpoint slots, adding an
// edge within a connected component is exactly the operation closing a cycle.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Clock = std::chrono::steady_clock;
struct Row {
    std::vector<int> columns;
    std::vector<std::pair<int,int>> edges;
};

class Forest {
    struct Change { int winner, loser, old_size; };
    std::vector<int> parent, size;
    std::vector<Change> history;
    int root(int x) const {
        while (parent[x] != x) x=parent[x];
        return x;
    }
public:
    explicit Forest(int n) : parent(n), size(n,1) {std::iota(parent.begin(),parent.end(),0);}
    size_t checkpoint() const {return history.size();}
    bool join(int x,int y) {
        x=root(x); y=root(y);
        if (x==y) return false;
        if (size[x]<size[y]) std::swap(x,y);
        history.push_back({x,y,size[x]});
        parent[y]=x; size[x]+=size[y];
        return true;
    }
    void rollback(size_t n) {
        while (history.size()>n) {
            auto h=history.back(); history.pop_back();
            parent[h.loser]=h.loser; size[h.winner]=h.old_size;
        }
    }
};

class Search {
    struct Node {int l,r,u,d,col,row;};
    std::vector<Node> a;
    std::vector<int> count, chosen;
    const std::vector<Row>& rows;
    Forest forest;
    const uint64_t limit;
    const double seconds;
    Clock::time_point started;
    bool found=false, stopped=false;
    uint64_t nodes=0, cycle_rejects=0, trials=0;
    size_t max_depth=0, best_covered=0;
    std::vector<int> best_ids;
    void cover(int c) {
        a[a[c].l].r=a[c].r; a[a[c].r].l=a[c].l;
        for(int i=a[c].d;i!=c;i=a[i].d)
            for(int j=a[i].r;j!=i;j=a[j].r) {
                a[a[j].u].d=a[j].d; a[a[j].d].u=a[j].u; --count[a[j].col];
            }
    }
    void uncover(int c) {
        for(int i=a[c].u;i!=c;i=a[i].u)
            for(int j=a[i].l;j!=i;j=a[j].l) {
                ++count[a[j].col]; a[a[j].u].d=j; a[a[j].d].u=j;
            }
        a[a[c].l].r=c; a[a[c].r].l=c;
    }
    double elapsed() const {return std::chrono::duration<double>(Clock::now()-started).count();}
    void visit() {
        if ((limit && nodes>=limit) || elapsed()>=seconds) {stopped=true; return;}
        ++nodes; max_depth=std::max(max_depth,chosen.size());
        size_t covered=0;
        for(int id:chosen) covered+=rows[id].columns.size();
        if(covered>best_covered){best_covered=covered;best_ids=chosen;}
        if (!a[0].r) {found=true; return;}
        int c=a[0].r;
        for(int j=a[c].r;j;j=a[j].r) if(count[j]<count[c]) c=j;
        if (!count[c]) return;
        // Cycle-invalid rows cannot belong to any descendant of this state.
        // Inspect a bounded number of low-support columns to strengthen MRV.
        if(count[c]<=64) {
            auto valid_count=[&](int col){
                int n=0;
                for(int i=a[col].d;i!=col;i=a[i].d){
                    size_t cp=forest.checkpoint(); bool ok=true;
                    for(auto [u,v]:rows[a[i].row].edges)
                        if(!forest.join(u,v)){ok=false;break;}
                    forest.rollback(cp);
                    n+=ok;
                }
                return n;
            };
            int best=valid_count(c), inspected=0;
            if(!best)return;
            for(int j=a[0].r;j && inspected<12;j=a[j].r){
                if(j==c || count[j]>64)continue;
                ++inspected;int n=valid_count(j);
                if(!n)return;
                if(n<best){c=j;best=n;}
            }
        }
        cover(c);
        for(int i=a[c].d;i!=c;i=a[i].d) {
            if ((++trials%128==0) && elapsed()>=seconds) {stopped=true; break;}
            auto checkpoint=forest.checkpoint();
            int id=a[i].row; bool ok=true;
            for(auto [u,v]:rows[id].edges) if (!forest.join(u,v)) {ok=false; break;}
            if(ok) {
                chosen.push_back(id);
                for(int j=a[i].r;j!=i;j=a[j].r) cover(a[j].col);
                visit();
                if(found) return;
                for(int j=a[i].l;j!=i;j=a[j].l) uncover(a[j].col);
                chosen.pop_back();
            } else ++cycle_rejects;
            forest.rollback(checkpoint);
            if(stopped) break;
        }
        uncover(c);
    }
public:
    Search(int ncols,int ncomp,const std::vector<Row>& catalogue,uint64_t seed,
           uint64_t budget,double wall)
      : a(ncols+1), count(ncols+1), rows(catalogue), forest(ncomp), limit(budget), seconds(wall) {
        for(int c=0;c<=ncols;++c) a[c]={(c+ncols)%(ncols+1),(c+1)%(ncols+1),c,c,c,-1};
        std::vector<int> order(rows.size());
        std::iota(order.begin(),order.end(),0);
        if(seed) {std::mt19937_64 engine(seed);std::shuffle(order.begin(),order.end(),engine);}
        std::vector<int> freq(ncols);
        for(const auto& row:rows)for(int col:row.columns)++freq[col];
        std::vector<double> score(rows.size());
        for(size_t i=0;i<rows.size();++i){
            for(int c:rows[i].columns)score[i]+=1.0/std::sqrt(freq[c]);
            if(seed%2==0)score[i]=rows[i].columns.size();
        }
        std::stable_sort(order.begin(),order.end(),[&](int i,int j){return score[i]>score[j];});
        for(int id:order) {
            int first=-1, last=-1;
            for(int col:rows[id].columns) {
                int c=col+1,j=static_cast<int>(a.size()),u=a[c].u;
                a.push_back({j,j,u,c,c,id}); a[u].d=j; a[c].u=j; ++count[c];
                if(first<0) first=j;
                else {a[last].r=j; a[j].l=last; a[j].r=first; a[first].l=j;}
                last=j;
            }
        }
    }
    void run() {
        started=Clock::now();visit();
        const char* status=found?"FOUND":(stopped?"BUDGET":"EXHAUSTED");
        std::cout<<"{\"status\":\""<<status<<"\",\"nodes\":"<<nodes
                 <<",\"row_trials\":"<<trials<<",\"cycle_rejects\":"<<cycle_rejects
                 <<",\"max_depth\":"<<max_depth<<",\"seconds\":"<<elapsed()<<",\"row_ids\":[";
        for(size_t k=0;k<chosen.size();++k) {if(k) std::cout<<',';std::cout<<chosen[k];}
        std::cout<<"],\"best_covered\":"<<best_covered<<",\"best_ids\":[";
        for(size_t k=0;k<best_ids.size();++k){if(k)std::cout<<',';std::cout<<best_ids[k];}
        std::cout<<"]}\n";
    }
};

int main(int argc,char**argv) {
    try {
        if(argc!=5) throw std::runtime_error("usage: row_dlx problem seconds node_limit seed");
        double seconds=std::stod(argv[2]);
        if(!std::isfinite(seconds)||seconds<=0) throw std::runtime_error("invalid time budget");
        std::ifstream in(argv[1]);
        int ncols,ncomp,nrows;
        if(!(in>>ncols>>ncomp>>nrows)||ncols<=0||ncomp<1||nrows<0) throw std::runtime_error("bad input header");
        std::vector<Row> rows(nrows);
        for(Row& row:rows) {
            int cols=0,arcs=0;
            if(!(in>>cols>>arcs)||cols<1||cols>ncols||arcs<1) throw std::runtime_error("bad row header");
            std::set<int> seen;
            for(int i=0,c;i<cols;++i) {
                if(!(in>>c)||c<0||c>=ncols||!seen.insert(c).second) throw std::runtime_error("bad column");
                row.columns.push_back(c);
            }
            for(int i=0,u,v;i<arcs;++i) {
                if(!(in>>u>>v)||u<0||v<0||u>=ncomp||v>=ncomp) throw std::runtime_error("bad component");
                row.edges.emplace_back(u,v);
            }
        }
        std::string junk; if(in>>junk) throw std::runtime_error("unexpected trailing input");
        if(argv[3][0]=='-'||argv[4][0]=='-') throw std::runtime_error("unsigned node limit/seed required");
        Search(ncols,ncomp,rows,std::stoull(argv[4]),std::stoull(argv[3]),seconds).run();
    } catch(const std::exception& e) {std::cerr<<e.what()<<'\n';return 1;}
}
