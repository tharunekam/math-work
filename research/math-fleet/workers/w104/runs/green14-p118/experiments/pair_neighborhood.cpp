// Compile via build_neighborhood.py. Each derived graph edge is justified by
// exclude_pair_from_row in RowExclusions.lean under the current branch pins.
#include <fstream>
#include <unordered_map>

using Graph = std::array<Points, board>;
using Neighborhoods = std::array<Graph, board>;
Neighborhoods completes{};

void prepare_edges() {
    for (int p = 0; p < board; ++p) {
        for (int q = 0; q < board; ++q) {
            if (p == q) continue;
            for (int r : {2*p-q, 2*q-p}) {
                if (0 <= r && r < board) include(completes[p][q],r);
            }
            if ((p+q)%2 == 0) include(completes[p][q],(p+q)/2);
        }
    }
}

void add_red_edges(Graph& graph, int red) {
    for (int p=0; p<board; ++p)
        for (int k=0; k<blocks; ++k)
            graph[p][k] |= completes[red][p][k];
}

struct PairCounts {
    Word splits=0, leaves=0, red_forces=0, blue_forces=0, edges=0;
};
std::vector<int> plan;
int pair_limit=2;
int row_budget=3;
int edge_rounds=0;

int population(const Points& data) {
    int count=0;
    for (auto word:data) count += std::popcount(word);
    return count;
}

// Learn p-q when no remaining position on this specific unhit row can be red
// alongside p and q. Edges derived earlier in this pass may be reused.
void infer(const Points& choices, const Points& free, Graph& graph,
           Points& blue, PairCounts& count) {
    visit_points(free,[&](int p) {
        Points remaining{};
        for (int k=0; k<blocks; ++k) remaining[k]=choices[k] & ~graph[p][k];
        if (!population(remaining)) {
            include(blue,p);
            return;
        }
        Points all=free;
        visit_points(remaining,[&](int r) {
            for (int k=0; k<blocks; ++k)
                all[k] &= graph[r][k] | completes[p][r][k];
        });
        for (int k=0;k<blocks;++k) all[k] &= ~graph[p][k];
        exclude(all,p);
        visit_points(all,[&](int q) {
            include(graph[p],q);
            include(graph[q],p);
            ++count.edges;
        });
    });
}

void search(State state, const RowIds& open, Graph graph, PairCounts& count,
            std::size_t index, int repeats=0) {
    if (open.empty()) throw std::runtime_error("unrefuted coloring");
    int best=16, point=-1;
    Points blue{}, free{};
    for (int k=0;k<blocks;++k) free[k]=state.possible[k] & ~state.red[k];
    std::vector<std::pair<int,Points>> small;
    for (int id:open) {
        Points choices=eligible(rows[id],state);
        int size=population(choices);
        if (size==0) { ++count.leaves; return; }
        if (size<best) {
            best=size;
            for (int k=0; k<blocks; ++k) {
                if (choices[k]) point=k*64+63-std::countl_zero(choices[k]);
            }
        }
        if (size>1 && size<=pair_limit && static_cast<int>(small.size())<row_budget)
            small.emplace_back(size,choices);
        if (size<=1) continue;
        Points common=free;
        visit_points(choices,[&](int r) {
            for (int k=0;k<blocks;++k) common[k] &= graph[r][k];
        });
        for (int k=0;k<blocks;++k) blue[k] |= common[k];
    }
    if (best>1) {
        auto initial_edges=count.edges;
        for (const auto& item:small) infer(item.second,free,graph,blue,count);
        const auto removed=population(blue);
        if (removed) {
            for (int k=0;k<blocks;++k) state.possible[k] &= ~blue[k];
            count.blue_forces+=removed;
            search(state,open,std::move(graph),count,index);
            return;
        }
        if (count.edges>initial_edges && repeats<edge_rounds) {
            search(state,open,std::move(graph),count,index,repeats+1);
            return;
        }
        if (index<plan.size()) {
            int candidate=plan[index];
            if (candidate>=0 && candidate<board && has(free,candidate)) point=candidate;
        }
    }
    RowIds next_open;
    next_open.reserve(open.size());
    for (int id:open) if (!has(rows[id].points,point)) next_open.push_back(id);
    State red=mark_red(state,point);
    for (int k=0;k<blocks;++k) red.possible[k] &= ~graph[point][k];
    auto forward=index<plan.size() ? index*2+1 : plan.size();
    if (best==1) ++count.red_forces; else ++count.splits;
    auto expanded=graph;
    add_red_edges(expanded,point);
    search(red,next_open,std::move(expanded),count,best==1 ? index:forward);
    if (best>1) {
        exclude(state.possible,point);
        search(state,open,std::move(graph),count,forward+1);
    }
}

int main(int argc,char** argv) {
    if (argc!=4 && argc!=5) return 2;
    if (argc==5) edge_rounds=std::stoi(argv[4]);
    pair_limit=std::stoi(argv[1]); row_budget=std::stoi(argv[2]);
    make_rows(); prepare_edges();
    std::unordered_map<int,std::vector<int>> plans;
    std::ifstream in(argv[3]);
    int id,length;
    while (in>>id>>length) {
        auto& seq=plans[id];seq.resize(length);
        for(auto& p:seq) if(!(in>>p)) return 2;
    }
    while(std::cin>>id) {
        State state{};
        for (Word& w:state.red) std::cin>>w;
        for (Word& w:state.possible) std::cin>>w;
        if (!std::cin) return 2;
        Graph g{};
        visit_points(state.red,[&](int p){add_red_edges(g,p);});
        RowIds open;
        for (int k=0;k<static_cast<int>(rows.size());++k) {
            bool hit=false;
            for (int j=0;j<blocks;++j) hit |= static_cast<bool>(state.red[j]&rows[k].points[j]);
            if (!hit) open.push_back(k);
        }
        PairCounts stats; plan=plans[id];
        search(state,open,std::move(g),stats,0);
        if (stats.leaves!=stats.splits+1) return 1;
        std::cout<<id<<' '<<stats.splits<<' '<<stats.leaves<<' '<<stats.red_forces<<' '
                 <<stats.blue_forces<<' '<<stats.edges<<std::endl;
    }
}
