#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

// The certificate chooses only a blue progression. Derive every alternative red
// branch and every new forced blue site from the two progression definitions.
constexpr int cells = 218;
using Set = std::bitset<cells>;
using Window = std::array<int,15>;
using PairTable = std::array<std::array<Set,cells>,cells>;

struct Verifier {
    std::vector<Window> windows;
    PairTable impossible{};
    std::vector<int> red;
    Set redMarks;
    uint64_t nodes = 0, leaves = 0;
    unsigned maxDepth = 0;

    Verifier() {
        for (int d=1; 14*d<cells; ++d) {
            for (int a=0; a+14*d<cells; ++a) {
                Window w{};
                for (int j=0;j<15;++j) w[j]=a+j*d;
                windows.push_back(w);
            }
        }
        for (int a=0; a<cells; ++a) {
            for (int d=1; a+2*d<cells; ++d) {
                std::array<int,3> t{a,a+d,a+2*d};
                for (int i=0;i<3;++i) for (int j=0;j<3;++j)
                    if (i!=j) impossible[t[i]][t[j]].set(t[3-i-j]);
            }
        }
    }
    Set withRed(int x,Set blue) {
        for (int r : red) blue |= impossible[x][r];
        if (blue[x] || (blue & redMarks).any()) throw std::runtime_error("inconsistent red branch");
        return blue;
    }
    void run(Set blue,unsigned depth) {
        unsigned char bytes[2];
        if (!std::cin.read(reinterpret_cast<char*>(bytes),2)) throw std::runtime_error("missing window");
        unsigned id=bytes[0]+256u*bytes[1];
        if (id>=windows.size()) throw std::runtime_error("invalid window number");
        ++nodes;
        if (depth>maxDepth) maxDepth=depth;
        bool terminal=true;
        for (int x : windows[id]) {
            if (redMarks[x]) throw std::runtime_error("window contains a known red point");
            if (blue[x]) continue;
            terminal=false;
            Set branch=withRed(x,blue);
            red.push_back(x); redMarks.set(x);
            run(branch,depth+1);
            red.pop_back(); redMarks.reset(x);
            blue.set(x);
        }
        if (terminal) ++leaves;
    }
};

int main(int argc,char** argv) {
    try {
        if (argc!=2) throw std::runtime_error("one signed input file required");
        static Verifier v;
        std::ifstream units(argv[1]);
        if (!units) throw std::runtime_error("missing units");
        Set fixed,blue;
        std::vector<int> red;
        int x,s;
        while (units>>x>>s) {
            if (x<0 || x>=cells || fixed[x] || (s!=1 && s!=-1)) throw std::runtime_error("invalid signed input");
            fixed.set(x);
            if (s==1) red.push_back(x); else blue.set(x);
        }
        if (!units.eof() || !fixed.any()) throw std::runtime_error("invalid unit file");
        for (int r : red) {
            blue=v.withRed(r,blue);
            v.red.push_back(r); v.redMarks.set(r);
        }
        v.run(blue,0);
        if (std::cin.peek()!=std::char_traits<char>::eof()) throw std::runtime_error("unused certificate bytes");
        if (!std::cin.eof() || std::cin.bad()) throw std::runtime_error("certificate read failed");
        std::cout<<v.nodes<<" "<<v.leaves<<" "<<v.maxDepth<<"\n";
    } catch(const std::exception &e) {
        std::cerr<<e.what()<<"\n"; return 1;
    }
}
