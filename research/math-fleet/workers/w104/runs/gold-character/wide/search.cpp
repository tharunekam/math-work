// Witness generator, using independent polynomial-basis arithmetic up to degree 126.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <set>
#include <string>

using Word = __uint128_t;

Word decimal(const std::string& s) {
    Word n = 0;
    for (char c : s) n = 10*n + (c-'0');
    return n;
}

std::string digits(Word n) {
    if (n == 0) return "0";
    std::string s;
    while (n) {
        s.push_back(static_cast<char>('0'+n%10));
        n /= 10;
    }
    std::reverse(s.begin(),s.end());
    return s;
}

struct Field {
    Word top, modulus;
    Word multiply(Word a, Word b) const {
        Word v = 0;
        while (b) {
            if (b & 1) v ^= a;
            b >>= 1;
            a <<= 1;
            if (a & top) a ^= modulus;
        }
        return v;
    }
    Word power(Word a, Word e) const {
        Word v = 1;
        while (e) {
            if (e & 1) v = multiply(v,a);
            a = multiply(a,a);
            e >>= 1;
        }
        return v;
    }
};

int main() {
    int n, s, t;
    std::string modulus, inverse, root;
    while (std::cin >> n >> s >> t >> modulus >> inverse >> root) {
        if (n > 126 || n < 2 || s >= n || s < 2) return 1;
        Field f{Word(1)<<n,decimal(modulus)};
        Word N=f.top-1, D=Word(1)<<s, e=N/3*t, d=D+1+e;
        Word inv=decimal(inverse), omega=decimal(root);
        std::mt19937_64 rng(20261205+97*n+17*s+t);
        bool found=false;
        for (unsigned i=0;i<30000 && !found;i++) {
            Word x=i;
            if (i>=300) {
                x=Word(rng())<<64;
                x=(x | rng()) & N;
            }
            std::array<Word,6> pts{x,x^1,x^omega,x^omega^1,0,0};
            if (pts[0]==0 || pts[1]==0 || pts[2]==0 || pts[3]==0) continue;
            Word l=f.power(x,e);
            if (f.power(pts[1],e)!=l || f.power(pts[2],e)!=l || f.power(pts[3],e)!=l) continue;
            Word z=f.power(f.power(x,D)^x,inv);
            pts[4]=z^omega^1;
            pts[5]=pts[4]^1;
            if (pts[4]==0 || pts[5]==0 || f.power(pts[4],e)!=f.multiply(l,omega)
                || f.power(pts[5],e)!=f.multiply(l,omega^1)) continue;
            Word b=f.power(x,d)^f.power(x^1,d);
            if (std::set<Word>(pts.begin(),pts.end()).size()!=6) return 2;
            for (Word v:pts) if ((f.power(v,d)^f.power(v^1,d))!=b) return 3;
            std::cout<<"{\"n\":"<<n<<",\"s\":"<<s<<",\"t\":"<<t<<",\"modulus\":"<<modulus<<",\"inputs\":[";
            for(unsigned j=0;j<pts.size();++j) std::cout<<(j?",":"")<<digits(pts[j]);
            std::cout<<"],\"output\":"<<digits(b)<<"}\n"<<std::flush;
            found=true;
        }
        if (!found) std::cerr<<"unresolved "<<n<<" "<<s<<" "<<t<<"\n";
    }
}
