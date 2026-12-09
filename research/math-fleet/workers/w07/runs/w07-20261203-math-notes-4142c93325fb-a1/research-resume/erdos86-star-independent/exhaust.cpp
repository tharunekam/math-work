// Stand-alone verifier for the distinguished empty square of Q5.
// All 32 masks record incident directions, including both ends of every edge.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string_view>
#include <vector>

using Mask = int;
using U32 = std::uint32_t;
using Count = std::uint64_t;
using Corners = std::array<Mask,4>;
using Row = std::array<Mask,3>;
constexpr int N=5;
constexpr int sides[4][3]={{0,1,0},{2,3,0},{0,2,1},{1,3,1}};
constexpr int outer[3]={1,2,4};
constexpr int pairs[3]={3,5,6};
int count(Mask m) {return std::popcount(static_cast<unsigned>(m));}
int bit(int m, int i) {return (m>>i)&1;}
int vertex(int layer, int corner) {return 4*layer+corner;}
U32 flag(int m) {return U32{1}<<m;}
int graph[32];
int contribution[N][32];
U32 best_stars[1<<20];

void make_star_table() {
    // A local index records four external edge bits at each of five neighbors.
    for(int i=0;i<N;++i) for(int m=0;m<32;++m) {
        int compressed=0,k=0;
        for(int j=0;j<N;++j) if(j!=i) compressed |= bit(m,j)<<k++;
        contribution[i][m]=compressed<<(4*i);
    }
    for(int index=0;index<(1<<20);++index) {
        int near[N]={}, cost[N]={}, conflicts[N]={};
        for(int i=0;i<N;++i) {
            int k=4*i;
            for(int j=0;j<N;++j) if(i!=j) near[i] |= bit(index,k++)<<j;
            cost[i]=count(near[i]);
        }
        for(int i=0;i<N;++i) for(int j=0;j<N;++j)
            if(bit(near[i],j) && bit(near[j],i)) conflicts[i] |= 1<<j;
        int best=-100,scores[32]={};
        for(int t=0;t<32;++t) {
            if(t) {
                int i=std::countr_zero(static_cast<unsigned>(t)), prev=t&(t-1);
                // Each added edge earns 32 points and all costs sum to at most 20.
                scores[t]=(conflicts[i]&prev) || scores[prev]==-100
                    ? -100 : scores[prev]+32-cost[i];
            }
            if(scores[t]>best) {best=scores[t];best_stars[index]=0;}
            if(scores[t]==best) best_stars[index] |= flag(t);
        }
    }
}

// Cross-check every table entry by decoding the five nibbles afresh,
// trying all 32 subsets by their defining pair and cost conditions.
void check_star_table() {
    for(int index=0;index<(1<<20);++index) {
        int near[N]={};
        for(int i=0;i<N;++i) {
            int nibble=(index>>(4*i))&15, below=(1<<i)-1;
            near[i]=(nibble&below)|((nibble&~below)<<1);
            assert(contribution[i][near[i]]==(nibble<<(4*i)));
        }
        int max_size=-1, min_cost=0;
        U32 opt=0;
        for(int t=0;t<32;++t) {
            bool feasible=true; int size=0, cost=0;
            for(int i=0;i<N;++i) if(bit(t,i)) {
                ++size;cost+=count(near[i]);
                for(int j=0;j<i;++j) if(bit(t,j) && bit(near[i],j) && bit(near[j],i))
                    feasible=false;
            }
            if(!feasible) continue;
            if(size>max_size || (size==max_size && cost<min_cost)) {
                max_size=size; min_cost=cost; opt=0;
            }
            if(size==max_size && cost==min_cost) opt|=flag(t);
        }
        assert(opt==best_stars[index]);
    }
}

bool stable(int v) {
    int index=0;
    for(int i=0;i<N;++i) index |= contribution[i][graph[v^(1<<i)]];
    return (best_stars[index] & flag(graph[v]))!=0;
}

int defect() {
    int value=0;
    for(int v=0;v<32;++v) for(int i=0;i<N;++i) for(int j=0;j<i;++j) {
        if(bit(v,i)||bit(v,j)) continue;
        int parallel_i = bit(graph[v],i)+bit(graph[v^(1<<j)],i);
        int parallel_j = bit(graph[v],j)+bit(graph[v^(1<<i)],j);
        assert(parallel_i+parallel_j<4);
        if(parallel_i==0 && parallel_j==0) ++value;
        if((parallel_i==2 && parallel_j==0)||(parallel_i==0 && parallel_j==2)) --value;
    }
    int degree_sum=0, adjacent_pairs=0;
    for(int m:graph) {
        int deg=count(m); degree_sum+=deg; adjacent_pairs+=deg*(deg-1)/2;
    }
    assert(value==80+adjacent_pairs-2*degree_sum);
    return value;
}

std::vector<Corners> corner_cases(bool all_corners) {
    std::vector<Corners> reps;
    int allowed[4]={3,5,6,7};
    for(int a:allowed) for(int b:allowed) for(int c:allowed) for(int d:allowed) {
        Corners s={a,b,c,d}; bool canonical=true;
        if(all_corners) {reps.push_back(s);continue;}
        Row p={0,1,2};
        do {
            for(int shift=0;shift<4;++shift) for(int swap=0;swap<2;++swap) {
                Corners image{};
                for(int v=0;v<4;++v) {
                    int target=(swap?(2*bit(v,0)+bit(v,1)):v)^shift;
                    for(int i=0;i<3;++i) image[target]|=bit(s[v],i)<<p[i];
                }
                if(image<s) canonical=false;
            }
        } while(std::next_permutation(p.begin(),p.end()));
        if(canonical) reps.push_back(s);
    }
    return reps;
}

struct Counts {
    Count charged=0, radius_two=0, open_rows=0, partial=0, complete=0, positive=0;
};

// For each vertex of a square with its four-bit edge pattern, record which
// of its two in-plane edges are present.
int plane_star[16][4];

std::map<int,Count> defect_histogram;

struct Search {
    Corners corners;
    Counts stats;
    explicit Search(Corners mask):corners(mask) {}
    std::array<std::vector<Row>,4> first_choices, second_choices;
    std::array<int,4> order{};
    std::array<bool,4> assigned{};

    void fixed_neighborhood(Row top) {
        int charge=0;
        for(int d=0;d<3;++d) for(int k=0;k<4;++k) {
            auto [v,w,i]=sides[k];
            if(!bit(top[d],k) && bit(corners[v],d) && bit(corners[w],d))
                charge += corners[v]==7 || corners[w]==7 ? 2 : 1;
        }
        if(charge>=4) return;
        ++stats.charged;
        for(int v=0;v<4;++v) {
            graph[v]=corners[v]<<2;
            for(int d=0;d<3;++d)
                graph[vertex(outer[d],v)]=plane_star[top[d]][v] | (bit(corners[v],d)<<(d+2));
        }
        for(int v=0;v<4;++v) {
            // Six edges from this corner's one-exterior-coordinate vertices to
            // its two-exterior-coordinate vertices. Each shows up at a unique source.
            Row base{};
            for(int d=0;d<3;++d) base[d]=graph[vertex(outer[d],v)];
            auto &choices=first_choices[v]; choices.clear();
            for(int links=0;links<64;++links) {
                int k=0; Row row=base;
                for(int d=0;d<3;++d) for(int f=0;f<3;++f) if(f!=d)
                    row[d] |= bit(links,k++)<<(f+2);
                for(int d=0;d<3;++d) graph[vertex(outer[d],v)]=row[d];
                if(stable(v)) choices.push_back(row);
            }
            if(choices.empty()) return;
        }
        join_first(0);
    }

    void join_first(int v) {
        if(v==4) {++stats.radius_two; extend(); return;}
        for(auto row:first_choices[v]) {
            for(int d=0;d<3;++d) graph[vertex(outer[d],v)]=row[d];
            join_first(v+1);
        }
    }

    bool build_second_choices(int v) {
        Row base{},last_axis{};
        for(int j=0;j<3;++j) {
            int layer=pairs[j];
            for(int d=0;d<3;++d) {
                if(bit(layer,d))
                    base[j] |= graph[vertex(layer^outer[d],v)] & (1<<(d+2));
                else last_axis[j]=d+2;
            }
        }
        // For a one-exterior-coordinate center, all but two neighboring masks
        // are already fixed. Tabulate its test on the possible masks of that pair.
        bool allowed[3][8][8]={};
        int options[3][8]={};
        for(int j=0;j<3;++j) for(int a=0;a<8;++a)
            options[j][a]=base[j]|(a&3)|(bit(a,2)<<last_axis[j]);
        for(int j=0;j<3;++j) for(int k=j+1;k<3;++k) {
            int center_layer=pairs[j]&pairs[k];
            int center=vertex(center_layer,v);
            int d=std::countr_zero(static_cast<unsigned>(pairs[j]^center_layer))+2;
            int f=std::countr_zero(static_cast<unsigned>(pairs[k]^center_layer))+2;
            int fixed=0;
            for(int i=0;i<N;++i) if(i!=d && i!=f)
                fixed |= contribution[i][graph[center^(1<<i)]];
            for(int a=0;a<8;++a) for(int b=0;b<8;++b) {
                int index=fixed|contribution[d][options[j][a]]|contribution[f][options[k][b]];
                // The three pairs (0,1),(0,2),(1,2) have unique sums.
                allowed[j+k-1][a][b]=(best_stars[index]&flag(graph[center]))!=0;
            }
        }
        auto &out=second_choices[v];out.clear();
        for(int a=0;a<8;++a) for(int b=0;b<8;++b) if(allowed[0][a][b])
            for(int c=0;c<8;++c) if(allowed[1][a][c]&&allowed[2][b][c])
                out.push_back({options[0][a],options[1][b],options[2][c]});
        return !out.empty();
    }

    void extend() {
        for(int v=0;v<4;++v) if(!build_second_choices(v)) return;
        ++stats.open_rows;
        order={0,1,2,3};
        std::stable_sort(order.begin(),order.end(),[&](int a,int b) {
            return second_choices[a].size()<second_choices[b].size();
        });
        join_second(0);
    }

    void join_second(int level) {
        if(level==4) {++stats.partial; finish();return;}
        int v=order[level];
        for(const Row &row:second_choices[v]) {
            bool consistent=true;
            for(int i=0;i<2;++i) if(assigned[v^(1<<i)])
                for(int j=0;j<3;++j)
                    if(bit(row[j],i)!=bit(graph[vertex(pairs[j],v^(1<<i))],i))
                        consistent=false;
            if(!consistent) continue;
            for(int j=0;j<3;++j) graph[vertex(pairs[j],v)]=row[j];
            assigned[v]=true;
            join_second(level+1);
            assigned[v]=false;
        }
    }

    void finish() {
        // All exterior-direction edges to the final layer already have values.
        Corners base{};
        for(int v=0;v<4;++v) for(int d=0;d<3;++d)
            base[v] |= graph[vertex(7^outer[d],v)] & (1<<(d+2));
        for(int p=0;p<15;++p) {
            for(int v=0;v<4;++v) graph[vertex(7,v)]=base[v]|plane_star[p][v];
            bool ok=true;
            for(int layer:{3,5,6,7}) for(int v=0;v<4;++v)
                if(!stable(vertex(layer,v))) {ok=false;break;}
            if(!ok) continue;
            // Independent consistency and direct face checks at each retained graph.
            for(int v=0;v<32;++v) {
                assert(stable(v));
                for(int i=0;i<N;++i) assert(bit(graph[v],i)==bit(graph[v^(1<<i)],i));
            }
            ++stats.complete;
            int D=defect();
            ++defect_histogram[D];
            if(D>0) {
                ++stats.positive;
                std::cerr<<"Positive graph";for(int m:graph) std::cerr<<" "<<m;
                std::cerr<<"\n";
            }
        }
    }

    Counts run() {
        for(int a=0;a<15;++a) for(int b=0;b<15;++b) for(int c=0;c<15;++c)
            fixed_neighborhood({a,b,c});
        return stats;
    }
};

int main(int argc, char **argv) {
    bool all_corners=argc==2 && std::string_view(argv[1])=="--all-corners";
    if(argc!=1 && !all_corners) return 2;
    for(int p=0;p<16;++p) for(int k=0;k<4;++k) if(bit(p,k)) {
        auto [v,w,i]=sides[k];plane_star[p][v]|=1<<i;plane_star[p][w]|=1<<i;
    }
    make_star_table();
    check_star_table();
    auto reps=corner_cases(all_corners); assert(reps.size()==(all_corners?256:16));
    std::cout<<"corners charge_lt_4 stable_corners compatible_rows consistent_edges stable_graphs positive\n";
    Count total=0;
    for(Corners s:reps) {
        auto results=Search{s}.run();total+=results.positive;
        for(int m:s) std::cout<<m;
        std::cout<<" "<<results.charged<<" "<<results.radius_two<<" "<<results.open_rows
                 <<" "<<results.partial<<" "<<results.complete<<" "<<results.positive<<std::endl;
    }
    std::cout<<"Defect histogram (D, count)\n";
    for(auto [D,number]:defect_histogram) std::cout<<D<<" "<<number<<"\n";
    return total==0?0:1;
}
