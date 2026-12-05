// Reuse the recorded W91 finite-field arithmetic and its polynomial encoding.
#define main full_archive_replay_main
#include "../fifth-range/independent_fifth_replay.cpp"
#undef main
#include <cmath>

using Pair = std::array<Word,2>;

int main(int argc, char** argv) {
    try {
        require(argc == 2, "pass the exact phase archive");
        std::ifstream in(argv[1]);
        require(in.good(), "archive open failure");
        Word q,p,k,h,t,n,u,v;
        Wide rows=0, proper=0, sites=0, checks=0, pair_bound=0, old_pairs=0;
        auto prime_list = primes_through_limit();
        std::map<Word,std::pair<Word,Word>> expected;
        for (auto ell : prime_list) {
            for (Wide a=ell,d=1; a<=limit; a*=ell,++d)
                if (a>=7) expected.emplace(a,std::make_pair(ell,d));
        }
        for (const auto& entry : expected) {
            require(bool(in>>q>>p>>k>>h>>t>>n>>u>>v), "incomplete row");
            require(q==entry.first && std::make_pair(p,k)==entry.second, "row ordering");
            require(t<q && n<q && u<q && v<q && (u||v), "row coordinate");
            Field f(q,p,k,h);
            const Word neg_n=f.negative(n);
            const Word d=q+1;
            Word b=1;
            while (Wide(b)*b<d) ++b;
            std::vector<Pair> baby{{1,0}};
            for (Word j=0;j<=b;++j) {
                const auto [x,y]=baby.back();
                baby.push_back({f.multiply(neg_n,y),f.add(x,f.multiply(t,y))});
            }
            auto dot = [&](Pair c,Pair s) {
                return f.add(f.multiply(c[0],s[0]),f.multiply(c[1],s[1]));
            };
            Pair start{u,v};
            for (Word offset=0;offset<d;offset+=b) {
                Word size=std::min(b,d-offset);
                for (Word j=0;j<size;++j) {
                    Word z=dot(baby[j],start);
                    require(z!=1 && f.multiply(n,z)!=1, "marked site in paired laps");
                }
                start={dot(baby[size],start),dot(baby[size+1],start)};
            }
            require(start==Pair{f.multiply(n,u),f.multiply(n,v)}, "lap scalar mismatch");
            require(f.multiply(n,start[0])!=1, "last site marked");
            ++rows; proper+=(k>1); sites+=d; checks+=2*d+1;
            pair_bound+=b+2+(d+b-1)/b;
            old_pairs+=(2*q+3+7)/8;
        }
        std::string extra;
        require(!(in>>extra) && in.eof(), "trailing input");
        std::cout<<"{\"complete_rows\":"<<rows<<",\"proper_powers\":"<<proper
                 <<",\"single_lap_points\":"<<sites<<",\"all_window_sites\":"<<checks
                 <<",\"rectangle_coordinate_pairs\":"<<pair_bound
                 <<",\"eight_step_checkpoint_pairs\":"<<old_pairs<<"}\n";
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n'; return 1;
    }
    return 0;
}
