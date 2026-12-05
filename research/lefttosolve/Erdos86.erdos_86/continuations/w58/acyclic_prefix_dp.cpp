// Exact acyclic, square-free edge maxima on Q3, Q4 and Q5.
// Compile with c++ -std=c++20 -O3 -Wall -Wextra -pedantic.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = unsigned;
using Label = std::uint16_t;
using Value = std::int8_t;

static void require(bool p, const char* why) {
    if (!p) throw std::runtime_error(why);
}
static Mask bit(int i) { return Mask(1) << i; }

struct Cube {
    int n, vertices, shore;
    Mask full;
    std::vector<int> even, odd, index;
    std::vector<Mask> even_neighbors;
    struct Face { Mask e, o; };
    std::vector<Face> faces;

    explicit Cube(int d) : n(d), vertices(1<<d), shore(vertices/2),
                            full(bit(shore)-1), index(vertices) {
        for (int x=0; x<vertices; ++x) {
            auto& side = (std::popcount(unsigned(x))%2) ? odd : even;
            index[x] = int(side.size());
            side.push_back(x);
        }
        for (int x : odd) {
            Mask v=0;
            for (int i=0; i<n; ++i) v |= bit(index[x^(1<<i)]);
            even_neighbors.push_back(v);
        }
        for (int x=0; x<vertices; ++x)
            for (int i=0; i<n; ++i) for (int j=0; j<i; ++j) {
                int a=1<<i, b=1<<j;
                if (x&(a|b)) continue;
                Face f{0,0};
                for (int y : {x,x^a,x^b,x^a^b})
                    ((std::popcount(unsigned(y))%2) ? f.o : f.e) |= bit(index[y]);
                faces.push_back(f);
            }
    }
    bool safe(Mask e, Mask o) const {
        for (Face f:faces) if ((e&f.e)==f.e && (o&f.o)==0) return false;
        return true;
    }
};

struct Relabel {
    std::array<Label,256> low{},high{};
    explicit Relabel(const std::vector<int>& p) {
        for (int mask=1; mask<256; ++mask) {
            int i=std::countr_zero(unsigned(mask)), prev=mask&(mask-1);
            low[mask]=low[prev] | (i<int(p.size()) ? bit(p[i]) : 0);
            high[mask]=high[prev] | (i+8<int(p.size()) ? bit(p[i+8]) : 0);
        }
    }
    Mask operator()(Mask m) const { return low[m&255] | high[m>>8]; }
};
struct Action { Relabel even,odd,back_odd; };

static std::vector<Action> actions(const Cube& c) {
    std::vector<Action> result;
    std::vector<int> p(c.n); std::iota(p.begin(),p.end(),0);
    do {
        std::vector<int> perm(c.vertices);
        for (int x=1; x<c.vertices; ++x)
            perm[x]=perm[x&(x-1)] | (1<<p[std::countr_zero(unsigned(x))]);
        for (int t:c.even) {
            std::vector<int> ep(c.shore),op(c.shore),inv(c.shore);
            for (int i=0; i<c.shore; ++i) {
                ep[i]=c.index[perm[c.even[i]]^t];
                op[i]=c.index[perm[c.odd[i]]^t];
                inv[op[i]]=i;
            }
            result.push_back({Relabel(ep),Relabel(op),Relabel(inv)});
        }
    } while (std::next_permutation(p.begin(),p.end()));
    return result;
}

struct Row {
    Mask even;
    std::vector<int> stab;
    std::vector<Label> canonical_odd;
    std::vector<Value> optimum;
};
struct Solver {
    const Cube& c;
    std::vector<Action> group;
    std::vector<int> row_of, transporter;
    std::vector<Row> rows;
    std::uint64_t safe_states=0, safe_orbits=0;
    explicit Solver(const Cube& cube) : c(cube), group(actions(c)), row_of(c.full+1,-1),
                                        transporter(c.full+1,-1) {
        for (Mask e=0; e<=c.full; ++e) {
            if (row_of[e]!=-1) continue;
            const int id=int(rows.size());
            Row row{e,{},{},{}};
            for (int g=0; g<int(group.size()); ++g) {
                Mask m=group[g].even(e);
                if (m==e) row.stab.push_back(g);
                row_of[m]=id;
                transporter[m]=g;  // g(e)=m, including its action on the odd shore.
            }
            const Mask count=c.full+1;
            row.canonical_odd.resize(count);
            std::vector<bool> visited(count,false);
            for (Mask o=0; o<count; ++o) {
                if (visited[o]) continue;
                for (int g:row.stab) {
                    Mask m=group[g].odd(o);
                    visited[m]=true;
                    row.canonical_odd[m]=Label(o);
                }
            }
            row.optimum.assign(count,Value(-1));
            rows.push_back(std::move(row));
        }
    }
    int get(Mask e,Mask o) const {
        const Row& r=rows[row_of[e]];
        return r.optimum[r.canonical_odd[group[transporter[e]].back_odd(o)]];
    }
    int solve() {
        for (Row& r:rows) {
            Mask e=r.even;
            std::vector<Mask> clash(c.shore);
            for (auto f:c.faces) if ((e&f.e)==f.e) {
                int u=std::countr_zero(f.o), v=std::countr_zero(f.o&(f.o-1));
                clash[u]|=bit(v); clash[v]|=bit(u);
            }
            // Remaining odd vertices must be independent in this conflict graph.
            std::vector<bool> independent(c.full+1,true);
            for (Mask m=1; m<=c.full; ++m) {
                Mask rest=m&(m-1);
                independent[m]=independent[rest] && !(rest&clash[std::countr_zero(m)]);
            }
            safe_states += std::uint64_t(std::count(independent.begin(),independent.end(),true))
                           * (group.size()/r.stab.size());
            for (Mask o=0; o<=c.full; ++o) {
                if (r.canonical_odd[o]!=o || !independent[c.full^o]) continue;
                ++safe_orbits;
                if (e==0 && o==0) {r.optimum[0]=0; continue;}
                int best=-1;
                for (Mask m=e; m; m&=m-1) {
                    Mask b=m&(~m+1);
                    best=std::max(best,get(e^b,o));
                }
                for (Mask m=o; m; m&=m-1) {
                    int v=std::countr_zero(m);
                    int prior=get(e,o^bit(v));
                    if (prior>=0) best=std::max(best,prior+std::popcount(e&c.even_neighbors[v]));
                }
                require(best>=0,"safe prefix was unreachable");
                r.optimum[o]=Value(best);
            }
        }
        return get(c.full,c.full);
    }
    std::vector<int> order() const {
        std::vector<int> answer;
        Mask e=c.full,o=c.full;
        while (e||o) {
            int value=get(e,o);
            bool found=false;
            for (int x=0; x<c.vertices && !found; ++x) {
                Mask b=bit(c.index[x]);
                if (std::popcount(unsigned(x))%2==0) {
                    if ((e&b) && get(e^b,o)==value) {e^=b; found=true;}
                } else if (o&b) {
                    int prior=get(e,o^b);
                    if (prior>=0 && prior+std::popcount(e&c.even_neighbors[c.index[x]])==value) {
                        o^=b; found=true;
                    }
                }
                if (found) answer.push_back(x);
            }
            require(found,"traceback missed an optimal predecessor");
        }
        std::reverse(answer.begin(),answer.end());
        return answer;
    }
};

// A separate full-labelled recurrence for dimensions up to four.
static int direct(const Cube& c) {
    const Mask count=bit(c.vertices);
    std::vector<Value> dp(count,Value(-1));
    dp[0]=0;
    for (Mask s=1; s<count; ++s) {
        Mask e=0,o=0;
        for (int i=0; i<c.shore; ++i) {
            if (s&bit(c.even[i])) e|=bit(i);
            if (s&bit(c.odd[i])) o|=bit(i);
        }
        if (!c.safe(e,o)) continue;
        for (Mask m=s; m; m&=m-1) {
            int x=std::countr_zero(m), prior=dp[s^bit(x)];
            if (prior<0) continue;
            int gain=0;
            if (std::popcount(unsigned(x))%2)
                for (int j=0; j<c.n; ++j) gain+=(s&bit(x^(1<<j)))!=0;
            dp[s]=Value(std::max(int(dp[s]),prior+gain));
        }
    }
    return dp.back();
}

static std::string verify(const Cube& c,const std::vector<int>& ord,int target) {
    std::vector<int> rank(c.vertices,-1);
    for (int i=0;i<c.vertices;++i) {
        require(rank.at(ord.at(i))==-1,"not a permutation"); rank[ord[i]]=i;
    }
    std::vector<Mask> kept(c.vertices);
    std::vector<std::vector<int>> oriented(c.vertices);
    std::vector<int> indegree(c.vertices);
    const int edges=c.shore*c.n;
    std::string hex((edges+3)/4,'0');
    std::vector<int> digits(hex.size());
    int total=0;
    for (int x:c.even) for (int i=0;i<c.n;++i) {
        int y=x^(1<<i),tail=x,head=y;
        if (rank[x]<rank[y]) {
            ++total; kept[x]|=bit(i); kept[y]|=bit(i);
            int base=x&~(1<<i);
            int endpoint=(base&((1<<i)-1)) | ((base>>(i+1))<<i);
            int p=i*c.shore+endpoint;
            digits[p/4]|=1<<(p%4);
        } else {tail=y;head=x;}
        oriented[tail].push_back(head); ++indegree[head];
    }
    require(total==target,"edge count");
    for (int x=0;x<c.vertices;++x) for (int i=0;i<c.n;++i) for (int j=0;j<i;++j) {
        const Mask a=bit(i),b=bit(j);
        require(!(kept[x]&a) || !(kept[x]&b) || !(kept[x^int(a)]&b) ||
                !(kept[x^int(b)]&a),"full square");
    }
    std::vector<int> queue;
    for (int x=0;x<c.vertices;++x) if (!indegree[x]) queue.push_back(x);
    for (std::size_t p=0;p<queue.size();++p)
        for (int y:oriented[queue[p]]) if (--indegree[y]==0) queue.push_back(y);
    require(int(queue.size())==c.vertices,"directed cycle");
    for (std::size_t j=0;j<digits.size();++j) hex[hex.size()-1-j]="0123456789abcdef"[digits[j]];
    return hex;
}

int main() {
    std::cout << "{\n  \"dimensions\": [\n";
    for (int n=3;n<=5;++n) {
        Cube c(n); Solver solver(c); int best=solver.solve();
        auto ord=solver.order(); std::string hex=verify(c,ord,best);
        if (n<=4) require(direct(c)==best,"labelled recurrence disagrees");
        std::cout<<"    {\"n\": "<<n<<", \"isometries\": "<<solver.group.size()
                 <<", \"even_subset_orbits\": "<<solver.rows.size()
                 <<", \"safe_states\": "<<solver.safe_states<<", \"safe_state_orbits\": "<<solver.safe_orbits
                 <<", \"maximum_edges\": "<<best<<", \"mask_hex\": \""<<hex
                 <<"\", \"full_labelled_dp_checked\": "<<(n<=4?"true":"false")<<", \"order\": [";
        for (std::size_t i=0;i<ord.size();++i) std::cout<<(i?", ":"")<<ord[i];
        std::cout<<"]}"<<(n==5?"\n":",\n");
    }
    std::cout << "  ]\n}\n";
}
