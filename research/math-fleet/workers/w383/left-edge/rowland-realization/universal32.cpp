// Rule 30 moving-column clock enumeration. Requires C++20.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint32_t;
using Column = std::uint64_t;
struct Prefix { Column column; Word a, b; unsigned period; std::string path; };

// For a fixed source pair, integrate one chosen initial bit through its period.
static std::pair<Word,Word> integrate(Word a, Word b, unsigned period, Word bit) {
    Word word = 0;
    for (unsigned t = 0; t < period; ++t) {
        word |= bit << t;
        bit = ((a >> t) & 1u) ^ (((b >> t) & 1u) | bit);
    }
    return {word,bit};
}

static std::vector<Prefix> starts32() {
    std::vector<Prefix> todo{{1,0,1,1,""}}, out;
    while (!todo.empty()) {
        Prefix x = todo.back();
        todo.pop_back();
        while (x.period < 32) {
            auto [z, ez] = integrate(x.a,x.b,x.period,0);
            auto [o, eo] = integrate(x.a,x.b,x.period,1);
            ++x.column;
            Word previous = x.b;
            if (ez == eo) {
                x.b = ez ? o : z;
            } else if (ez) {
                previous |= previous << x.period;
                x.b = z | (o << x.period);
                x.period *= 2;
            } else {
                todo.push_back({x.column,previous,o,x.period,x.path+"1"});
                x.path += "0";
                x.b = z;
            }
            x.a = previous;
        }
        out.push_back(x);
    }
    return out;
}

// Compose the temporal unary Boolean updates over lengths 1,2,4,8,16.
// b!=0 supplies a reset somewhere on the circle. Verify each output word
// independently against all 32 rule equations.
static inline Word next32(Word a, Word b) {
    Word u = std::rotl(~b,1), c = std::rotl(a^b,1);
    for (int distance : {1,2,4,8,16}) {
        c ^= u & std::rotl(c,distance);
        u &= std::rotl(u,distance);
    }
    if (u || ((std::rotr(c,1)^(b|c)) != a))
        throw std::runtime_error("nonzero-driver word verification failed");
    return c;
}

int main(int argc, char** argv) {
    const Column horizon = argc>1 ? std::stoull(argv[1]) : 60000000;
    const bool first64 = argc>2 && std::string(argv[2])=="first64";
    auto todo = starts32();
    if (todo.size()!=16) throw std::runtime_error("missing period-32 branch");
    std::sort(todo.begin(),todo.end(),[](const Prefix& a,const Prefix& b){return a.column>b.column;});
    Column earliest = horizon+1;
    std::string witness;
    std::vector<Column> period32;
    for(const auto& x:todo) period32.push_back(x.column);
    std::sort(period32.begin(),period32.end());
    for(auto n:period32) std::cout << "first32 " << n << '\n';
    while (!todo.empty()) {
        Prefix x = todo.back();
        todo.pop_back();
        const Column stop = std::min(horizon,earliest-1);
        if (x.column>stop) continue;
        while (x.column<stop && x.b) {
            const Word c = next32(x.a,x.b);
            x.a=x.b; x.b=c; ++x.column;
        }
        std::cout << "endpoint " << x.path << ' ' << x.column << ' ' << x.a << ' ' << x.b << '\n';
        if (x.b || x.column>=stop) continue;
        auto [z,ez]=integrate(x.a,0,32,0);
        auto [o,eo]=integrate(x.a,0,32,1);
        if (ez==eo) throw std::runtime_error("zero driver must preserve or flip");
        if (!first64) throw std::runtime_error("unexpected zero driver before fixed horizon");
        if (ez) {
            earliest=x.column+1;
            witness=x.path;
            std::cout << "candidate64 " << earliest << ' ' << witness << '\n';
        } else {
            todo.push_back({x.column+1,0,o,32,x.path+"1"});
            todo.push_back({x.column+1,0,z,32,x.path+"0"});
        }
    }
    if (earliest<=horizon) std::cout << "earliest64 " << earliest << ' ' << witness << '\n';
    else std::cout << "no64_through " << horizon << '\n';
}
