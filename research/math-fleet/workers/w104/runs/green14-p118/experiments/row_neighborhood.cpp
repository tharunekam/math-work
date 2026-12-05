// An uncovered blue progression must contain a red point. A board point adjacent
// to every candidate on this progression must be blue; adjacency means that
// this pair together with an already red point forms a red 3-progression.
#define main w04_reference_main
#include "../upstream/search.cpp"
#undef main
#include <fstream>
#include <unordered_map>

using Graph = std::array<Points, board>;
using Neighborhoods = std::array<Graph, board>;
Neighborhoods completes{};

void add_valid(Points& set, int p) {
    if (0 <= p && p < board) include(set,p);
}

void prepare_edges() {
    for (int p = 0; p < board; ++p)
        for (int q = 0; q < board; ++q) {
            if (p == q) continue;
            add_valid(completes[p][q],2*p-q);
            add_valid(completes[p][q],2*q-p);
            if ((p+q)%2 == 0) add_valid(completes[p][q],(p+q)/2);
        }
}

void extend(Graph& graph, int red) {
    for (int p = 0; p < board; ++p)
        for (int k = 0; k < blocks; ++k)
            graph[p][k] |= completes[red][p][k];
}

struct Extra {
    Word deductions = 0;
    Word rounds = 0;
};
int row_limit = 3;
std::vector<int> plan;

void explore(State state, const RowIds& open, const Graph& graph, Counts& count, Extra& extra,
             int depth, std::size_t plan_index) {
    ++count.nodes;
    count.max_depth = std::max(count.max_depth,depth);
    if (open.empty()) throw std::runtime_error("surviving coloring");
    int best = 16, selected = -1;
    Points removed{};
    for (int id : open) {
        Points choices = eligible(rows[id],state);
        int size = 0, high = -1;
        for (int k = 0; k < blocks; ++k) {
            size += std::popcount(choices[k]);
            if (choices[k]) high = k*64+63-std::countl_zero(choices[k]);
        }
        if (size == 0) { ++count.conflicts; return; }
        if (size < best) { best=size; selected=high; }
        if (size > row_limit || size == 1) continue;
        Points common=state.possible;
        visit_points(choices,[&](int p) {
            for (int k=0;k<blocks;++k) common[k] &= graph[p][k];
        });
        for (int k=0;k<blocks;++k) removed[k] |= common[k];
    }
    if (best > 1) {
        int deductions = 0;
        for (int k=0;k<blocks;++k) {
            if (removed[k] & state.red[k]) throw std::runtime_error("incompatible fixed red");
            deductions += std::popcount(removed[k]);
            state.possible[k] &= ~removed[k];
        }
        if (deductions) {
            extra.deductions += deductions;
            ++extra.rounds;
            explore(state,open,graph,count,extra,depth+1,plan_index);
            return;
        }
    }
    if (best>1 && plan_index<plan.size()) {
        int proposed=plan[plan_index];
        if (proposed>=0 && proposed<board && has(state.possible,proposed) && !has(state.red,proposed))
            selected=proposed;
    }
    RowIds remaining;
    remaining.reserve(open.size());
    for (int id : open) if (!has(rows[id].points,selected)) remaining.push_back(id);
    if (best == 1) ++count.forces;
    else ++count.splits;
    Graph enriched=graph;
    extend(enriched,selected);
    std::size_t next=plan_index<plan.size() ? 2*plan_index+1 : plan.size();
    explore(mark_red(state,selected),remaining,enriched,count,extra,depth+1,best==1 ? plan_index : next);
    if (best>1) {
        exclude(state.possible,selected);
        explore(state,open,graph,count,extra,depth+1,next+1);
    }
}

int main(int argc,char** argv) {
    if (argc!=2 && argc!=3) return 2;
    row_limit=std::stoi(argv[1]);make_rows();prepare_edges();
    std::unordered_map<int,std::vector<int>> plans;
    if (argc==3) {
        std::ifstream in(argv[2]);
        int label=0,length=0;
        while (in>>label>>length) {
            auto& values=plans[label];
            values.resize(length);
            for (auto& p:values) if (!(in>>p)) return 2;
        }
    }
    int id;
    while (std::cin>>id) {
        State state{};
        for (Word& w : state.red) std::cin>>w;
        for (Word& w : state.possible) std::cin>>w;
        if (!std::cin) return 2;
        Graph graph{};
        visit_points(state.red,[&](int p){extend(graph,p);});
        RowIds open;
        for (int k=0;k<static_cast<int>(rows.size());++k)
            if (!hits(rows[k].points,state.red)) open.push_back(k);
        Counts counts;Extra extra;
        plan=plans[id];
        explore(state,open,graph,counts,extra,0,0);
        if (counts.conflicts!=counts.splits+1) return 3;
        std::cout<<id<<' '<<counts.splits<<' '<<counts.conflicts<<' '<<counts.forces<<' '
                 <<extra.deductions<<' '<<extra.rounds<<' '<<counts.max_depth<<std::endl;
    }
}
