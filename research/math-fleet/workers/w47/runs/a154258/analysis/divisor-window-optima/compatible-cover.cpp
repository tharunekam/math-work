#include <algorithm>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <tuple>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

vector<int> odd_factors(int difference) {
    vector<int> factors;
    while (difference % 2 == 0) difference /= 2;
    for (int q = 3; 1LL * q * q <= difference; q += 2) {
        if (difference % q) continue;
        factors.push_back(q);
        while (difference % q == 0) difference /= q;
    }
    if (difference > 1) factors.push_back(difference);
    return factors;
}

bool prime(int q) {
    if (q < 2) return false;
    for (int i = 2; 1LL*i*i <= q; ++i) if (q % i == 0) return false;
    return true;
}

template<size_t N> struct Cover {
    using Mask = bitset<N>;
    struct Group {
        int prime, largest;
        vector<pair<int, Mask>> classes;
    };
    struct State {
        Mask points;
        int next, slots;
        bool operator==(const State&) const = default;
    };
    struct Hash {
        size_t operator()(const State& x) const {
            return hash<Mask>{}(x.points) ^ (uint64_t(x.next) << 23) ^ x.slots;
        }
    };
    vector<int> values;
    vector<Group> groups;
    vector<pair<int,int>> witness;
    unordered_set<State,Hash> failed;
    uint64_t nodes = 0;

    explicit Cover(const vector<int>& numbers) : values(numbers) {
        map<int, map<int,Mask>> all;
        for (int i=0; i<int(values.size()); ++i) for (int j=0; j<i; ++j) {
            for (int q : odd_factors(values[i]-values[j])) {
                auto& m=all[q][values[i]%q];
                m.set(i); m.set(j);
            }
        }
        for (const auto& [q,opts]:all) {
            Group g{q,0,{}};
            for (const auto& [r,m] : opts) {
                g.classes.emplace_back(r,m);
                g.largest=max(g.largest,int(m.count()));
            }
            groups.push_back(move(g));
        }
        sort(groups.begin(),groups.end(),[](const Group&a,const Group&b) {
            return a.largest!=b.largest ? a.largest>b.largest : a.prime<b.prime;
        });
    }

    bool search(Mask remaining, int available, int next) {
        const int count=remaining.count();
        if (count <= available) {
            int fresh=values.back()+1;
            for (int j=0; j<int(values.size()); ++j) if (remaining[j]) {
                while (!prime(fresh)) ++fresh;
                witness.emplace_back(fresh++,values[j]);
            }
            return true;
        }
        if (available==0 || next==int(groups.size())) return false;
        State state{remaining,next,available};
        if (failed.contains(state)) return false;
        ++nodes;
        vector<int> histogram(count+1,0);
        for (int g=next; g<int(groups.size()); ++g) {
            int best=0;
            for (const auto& [r,m] : groups[g].classes)
                best=max(best,int((m & remaining).count()));
            if (best>=2) ++histogram[best-1];
        }
        int capacity=available, slots=available;
        for (int gain=count; gain>=1 && slots; --gain) {
            int take=min(slots,histogram[gain]);
            capacity+=take*gain; slots-=take;
        }
        if (capacity>=count) {
            for (const auto& [r,m]:groups[next].classes) {
                if ((m & remaining).count()<2) continue;
                witness.emplace_back(groups[next].prime,r);
                if (search(remaining & ~m,available-1,next+1)) return true;
                witness.pop_back();
            }
            if (search(remaining,available,next+1)) return true;
        }
        failed.insert(move(state));
        return false;
    }

    void check(int budget) {
        Mask all;
        for(int i=0;i<int(values.size());++i)all.set(i);
        bool yes=search(all,budget,0);
        cout<<(yes ? "covered" : "uncovered")<<" "<<nodes;
        for(auto [q,r]:witness) cout<<" "<<q<<":"<<r;
        cout<<"\n";
    }
};

int main() {
    int m;
    if (!(cin>>m) || m<0) return 1;
    vector<int> xs;
    for (int x;cin>>x;) xs.push_back(x);
    if (xs.empty() || !is_sorted(xs.begin(),xs.end()) ||
        adjacent_find(xs.begin(),xs.end())!=xs.end()) return 2;
    if(xs.size()<=64) Cover<64>(xs).check(m);
    else if(xs.size()<=128) Cover<128>(xs).check(m);
    else if(xs.size()<=256) Cover<256>(xs).check(m);
    else if(xs.size()<=512) Cover<512>(xs).check(m);
    else throw runtime_error("The requested point set exceeds the largest compiled bitset");
}
