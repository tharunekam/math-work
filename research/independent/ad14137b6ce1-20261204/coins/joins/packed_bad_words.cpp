// Exact bounded signed-digit counting via the binary automaton of F(n),F(n+1).
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Packed = std::uint64_t;
using Id = std::uint32_t;
using Count = unsigned __int128;
constexpr Id unseen = std::numeric_limits<Id>::max();

std::string decimal(Count n) {
    if (n == 0) return "0";
    std::string digits;
    while (n > 0) {
        digits.push_back(static_cast<char>('0' + n % 10));
        n /= 10;
    }
    std::reverse(digits.begin(), digits.end());
    return digits;
}

Packed mix(Packed x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

struct Node {
    Packed left, right;
    Id even, odd;
};

class Automaton {
public:
    Automaton(int b, Id cap): budget(b), max_states(cap) {
        std::size_t nslots = 2;
        while (nslots < max_states + static_cast<std::size_t>(max_states)/3) nslots *= 2;
        slots.assign(nslots, unseen);
        nodes.reserve(cap);
        intern(0, static_cast<Packed>(b+1));  // F(0), F(1).
    }

    // By definition row p gives the least negative count with <=p positives.
    Packed odd_profile(Packed A, Packed B) const {
        const unsigned inf = budget+1;
        Packed result = 0;
        unsigned previous = inf;
        for (int i=0; i<=budget; ++i) {
            const unsigned b = static_cast<unsigned>(B & 15);
            result |= static_cast<Packed>(std::min(previous, b+1)) << (4*i);
            previous = static_cast<unsigned>(A & 15);
            A >>= 4;
            B >>= 4;
        }
        return result;
    }

    Id intern(Packed A, Packed B) {
        const auto mask = slots.size()-1;
        auto index = (mix(A) ^ mix(B+0x9e3779b97f4a7c15ULL)) & mask;
        for (;;) {
            const Id id = slots[index];
            if (id == unseen) {
                if (nodes.size()==max_states) return unseen;
                const Id added=static_cast<Id>(nodes.size());
                nodes.push_back({A,B,unseen,unseen});
                slots[index]=added;
                return added;
            }
            if (nodes[id].left==A && nodes[id].right==B) return id;
            index=(index+1)&mask;
        }
    }

    bool expand(Id stop) {
        for (; built<stop; ++built) {
            const Packed A=nodes[built].left, B=nodes[built].right;
            const Packed C=odd_profile(A,B);
            const Id even=intern(A,C), odd=intern(C,B);
            if (even==unseen || odd==unseen) return false;
            nodes[built].even=even;
            nodes[built].odd=odd;
        }
        return true;
    }

    bool bad(Id id) const { return (nodes[id].left >> (4*budget)) > unsigned(budget); }
    std::vector<Node> nodes;
private:
    int budget;
    Id max_states;
    Id built=0;
    std::vector<Id> slots;
};

struct Row {int width; Id states; Count bad;};

void save(const std::string& path, const std::string& hash, int budget,
          int max_width, Id cap, const std::string& status, const std::vector<Row>& rows) {
    const std::string tmp=path+".pending";
    std::ofstream f(tmp);
    f << "{\n  \"scope\": \"exact signed-residue counts only, without prefix protection\",\n"
      << "  \"source_sha256\": \"" << hash << "\",\n  \"budget_per_sign\": " << budget
      << ",\n  \"requested_width\": " << max_width << ",\n  \"state_cap\": " << cap
      << ",\n  \"status\": \"" << status << "\",\n  \"completed\": " << (status=="complete"?"true":"false")
      << ",\n  \"exact_through_width\": " << (rows.empty()?0:rows.back().width) << ",\n  \"rows\": [\n";
    for (std::size_t i=0;i<rows.size();++i) {
        const auto& row=rows[i];
        f << "    {\"width\":" << row.width << ",\"states\":" << row.states
          << ",\"bad\":\"" << decimal(row.bad) << "\"}" << (i+1<rows.size()?",":"") << "\n";
    }
    f << "  ]\n}\n";
    f.close();
    if (!f || std::rename(tmp.c_str(),path.c_str()) != 0)
        throw std::runtime_error("could not commit exact count receipt");
}

int main(int argc,char** argv) {
    if (argc!=7) {
        std::cerr << "usage: packed_bad_words budget width state_cap seconds output_json source_sha256\n";
        return 2;
    }
    const int budget=std::stoi(argv[1]), width=std::stoi(argv[2]), seconds=std::stoi(argv[4]);
    const auto caparg=std::stoull(argv[3]);
    if (budget<1 || budget>14 || width<1 || width>120 || seconds<1 || caparg<1 || caparg>100000000) return 2;
    const Id cap=static_cast<Id>(caparg);
    const auto start=std::chrono::steady_clock::now();
    Automaton graph(budget,cap);
    std::vector<Count> counts(1,1), next;
    std::vector<Row> rows;
    std::string status="complete";
    for(int l=1;l<=width;++l) {
        if (std::chrono::steady_clock::now()-start > std::chrono::seconds(seconds)) {status="time_cap";break;}
        const Id old=static_cast<Id>(counts.size());
        if (!graph.expand(old)) {status="state_cap";break;}
        next.assign(graph.nodes.size(),0);
        for(Id i=0;i<old;++i) {
            const auto& u=graph.nodes[i];
            next[u.even]+=counts[i];
            next[u.odd]+=counts[i];
        }
        Count total=0,bad=0;
        for(Id i=0;i<next.size();++i) {
            total+=next[i];
            if (graph.bad(i)) bad+=next[i];
        }
        if (total!=(Count(1)<<l)) throw std::runtime_error("word mass mismatch");
        rows.push_back({l,static_cast<Id>(next.size()),bad});
        counts.swap(next);
        save(argv[5],argv[6],budget,width,cap,l==width?"complete":"running",rows);
    }
    save(argv[5],argv[6],budget,width,cap,status,rows);
    const auto sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout << "budget " << budget << ' ' << status << " width " << (rows.empty()?0:rows.back().width)
              << " states " << (rows.empty()?0:rows.back().states) << " seconds " << sec << '\n';
}
