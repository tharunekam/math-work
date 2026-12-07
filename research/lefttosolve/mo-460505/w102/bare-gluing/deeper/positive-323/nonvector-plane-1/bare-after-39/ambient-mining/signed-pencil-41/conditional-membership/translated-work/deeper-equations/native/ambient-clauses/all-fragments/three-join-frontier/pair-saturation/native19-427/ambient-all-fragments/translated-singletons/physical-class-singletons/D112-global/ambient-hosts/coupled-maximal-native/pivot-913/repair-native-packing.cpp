// Randomized destroy-and-repair search. Every retained state passes all present
// incidence and cap constraints. A lower bound can be replayed without this code.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <utility>
#include <vector>
using namespace std;
constexpr int N = 1093, G = 37;
using Bits = bitset<N>;
using Mask = uint64_t;
struct Mark {
    int host, quad;
    Mask groups;
    vector<int> pos;
    Bits positive, ordinary, forbids;
};
struct State {
    Bits positive, ordinary, forbidden;
    Mask groups = 0;
    vector<int> chosen, shorts;
};
int sec[N][N][2];
vector<Mark> marks;
mt19937 rng;

bool fits(const State& s, const Mark& m) {
    return !(s.groups & m.groups)
        && (m.positive & (s.ordinary | s.forbidden)).none()
        && (m.ordinary & (s.ordinary | s.positive)).none()
        && (m.forbids & s.positive).none();
}
void insert(State& s,int id) {
    const Mark& m = marks[id];
    for(int x : m.pos) {
        if(s.positive[x]) continue;
        for(int y : s.shorts) {
            s.forbidden.set(sec[x][y][0]);
            s.forbidden.set(sec[x][y][1]);
        }
        s.positive.set(x);s.shorts.push_back(x);
    }
    s.ordinary |= m.ordinary;
    s.groups |= m.groups;
    s.chosen.push_back(id);
}
int count(Mask m) {return __builtin_popcountll(m);}
int rnd(int k) {return uniform_int_distribution<int>(0,k-1)(rng);}
int join(int a,int b,int sign) {
    int v=0,pow=1;
    for(int i=0;i<7;++i) {
        v += ((a%3 + sign*(b%3) + 6)%3)*pow;
        a/=3;b/=3;pow*=3;
    }
    return v;
}
int main(int argc,char**argv) {
    if(argc!=5) return 2;
    ifstream in(argv[1]);const char* out=argv[2];
    int rounds=stoi(argv[3]);rng.seed(stoul(argv[4]));
    array<int,N> axes;
    array<int,2187> idx{};
    for(int i=0;i<N;i++) {in>>axes[i];idx[axes[i]]=i;idx[join(0,axes[i],-1)]=i;}
    for(int i=0;i<N;i++) for(int j=i+1;j<N;j++) {
        for(int k=0;k<2;k++) sec[j][i][k]=sec[i][j][k]=idx[join(axes[i],axes[j],k?1:-1)];
    }
    int na,nm;State anchor;
    in>>na;
    for(int i=0,x;i<na;i++) {
        in>>x;anchor.positive.set(x);
        for(int y:anchor.shorts) {
            anchor.forbidden.set(sec[x][y][0]);anchor.forbidden.set(sec[x][y][1]);
        }
        anchor.shorts.push_back(x);
    }
    in>>nm;marks.resize(nm);
    for(auto& m:marks) {
        in>>m.host>>m.quad>>m.groups;
        for(int i=0,x;i<13;i++) {
            in>>x;
            if(m.quad&(1<<i)) {m.pos.push_back(x);m.positive.set(x);}
            else m.ordinary.set(x);
        }
        for(int x:m.pos) for(int y:m.pos) if(x<y) {
            m.forbids.set(sec[x][y][0]);m.forbids.set(sec[x][y][1]);
        }
    }
    array<vector<int>,6> fixed,incumbent,walk;
    for(int i=0;i<6;i++) for(auto p:{&fixed[i],&incumbent[i]}) {
        int n;in>>n; p->resize(n);for(auto& id:*p) in>>id;
    }
    if(!in) return 3;
    walk=incumbent;
    int best=0;
    auto cover=[](const vector<int>& a) {Mask m=0;for(int i:a)m|=marks[i].groups;return count(m);};
    for(const auto& v:incumbent) best=max(best,cover(v));
    for(int step=1;step<=rounds;++step) {
        const int base=(step-1)%6;
        State s=anchor;
        for(int i:fixed[base]) {if(!fits(s,marks[i])) return 4;insert(s,i);}
        vector<int> old=rnd(4)==0?incumbent[base]:walk[base];
        shuffle(old.begin(),old.end(),rng);
        int remove=2+rnd(3)+(rnd(5)==0?rnd(9):0);
        for(int id:old) {
            if(find(fixed[base].begin(),fixed[base].end(),id)!=fixed[base].end()) continue;
            if(remove>0) {--remove; continue;}
            if(!fits(s,marks[id]))return 5;insert(s,id);
        }
        vector<int> candidates(nm);
        for(int i=0;i<nm;i++)candidates[i]=i;
        while(true) {
            array<int,G> choices{};
            int n=0;
            for(int id:candidates) if(fits(s,marks[id])) {
                candidates[n++]=id;
                for(Mask bits=marks[id].groups;bits;bits &= bits-1)++choices[__builtin_ctzll(bits)];
            }
            candidates.resize(n);
            if(!n)break;
            int lo=nm+1;for(int c:choices) if(c)lo=min(lo,c);
            // Perturb group ordering as well as marked choices on each refill.
            int slack=rnd(3)?rnd(4):rnd(35), g=-1,eligible=0;
            for(int i=0;i<G;i++) if(choices[i] && choices[i]<=lo+slack && rnd(++eligible)==0)g=i;
            int selected=-1, alternatives=0;
            for(int id:candidates)if((marks[id].groups&(Mask(1)<<g)) && rnd(++alternatives)==0)selected=id;
            insert(s,selected);
        }
        int achieved=count(s.groups);
        if(achieved>=cover(incumbent[base]))incumbent[base]=s.chosen;
        if(achieved>=cover(walk[base]) || rnd(18)==0)walk[base]=s.chosen;
        else if(rnd(5)==0)walk[base]=incumbent[base];
        if(achieved>best) {
            best=achieved;ofstream f(out);f<<base+1<<" "<<step<<" "<<best<<"\n";
            for(int id:s.chosen)f<<marks[id].host<<" "<<marks[id].quad<<"\n";
            cerr<<"step "<<step<<" base "<<base+1<<" covered "<<best<<'\n';
        }
    }
    cout<<"best "<<best<<" rounds "<<rounds<<'\n';
}
