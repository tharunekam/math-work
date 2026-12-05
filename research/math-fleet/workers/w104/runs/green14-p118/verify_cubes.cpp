// Independent full-cover checker. The trace records only binary questions and
// terminal markers. Its raw colors include no geometrically implied points.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Words = std::array<Word, 4>;
using Batch = Word __attribute__((vector_size(32)));
constexpr int length = 218;
using Planes = std::array<std::vector<Word>, length>;

void interval(std::vector<Word>& row, int lo, int hi) {
    while (lo < hi) {
        const int take = std::min(hi-lo, 64-lo%64);
        const Word bits = take == 64 ? ~Word{0} : (Word{1} << take) - 1;
        row[lo/64] |= bits << (lo%64);
        lo += take;
    }
}

int fill(const std::vector<unsigned char>& trace, std::size_t& cursor, int lo,
         Planes& red, Planes& blue) {
    if (cursor == trace.size()) throw std::runtime_error("unfinished cover");
    const int point = trace[cursor++];
    if (point == 255) return lo+1;
    if (point >= length) throw std::runtime_error("invalid board point");
    int mid = fill(trace,cursor,lo,red,blue);
    int hi = fill(trace,cursor,mid,red,blue);
    interval(red[point],lo,mid);
    interval(blue[point],mid,hi);
    return hi;
}

bool empty(Batch x) {
    return (x[0] | x[1] | x[2] | x[3]) == 0;
}

int closeBatch(const Planes& sourceRed, const Planes& sourceBlue, int width, int firstWord) {
    std::array<Batch,length> red{}, blue{};
    Batch live{};
    for (int lane = 0; lane < 4; ++lane) {
        const int remainder = std::clamp(width-64*(firstWord+lane), 0, 64);
        live[lane] = remainder == 64 ? ~Word{0} : (Word{1} << remainder)-1;
        if (!live[lane]) continue;
        for (int p=0; p<length; ++p) {
            red[p][lane] = sourceRed[p][firstWord+lane];
            blue[p][lane] = sourceBlue[p][firstWord+lane];
            if (red[p][lane] & blue[p][lane]) throw std::runtime_error("inconsistent decision path");
        }
    }
    for (int pass=1; pass<=length+1; ++pass) {
        for (int d=1; 2*d<length; ++d) {
            for (int a=0; a+2*d<length; ++a) {
                const int b=a+d, c=b+d;
                blue[a] |= red[b] & red[c];
                blue[b] |= red[a] & red[c];
                blue[c] |= red[a] & red[b];
            }
        }
        for (int d=1; 14*d<length; ++d) {
            for (int a=0; a+14*d<length; ++a) {
                Batch all=live, atMostOneMissing=live;
                for (int i=0; i<15; ++i) {
                    Batch b=blue[a+i*d];
                    atMostOneMissing=(atMostOneMissing & b) | all;
                    all &= b;
                }
                live &= ~all;
                for (int i=0; i<15; ++i) {
                    int p=a+i*d;
                    red[p] |= atMostOneMissing & ~blue[p];
                }
            }
        }
        for(int p=0; p<length; ++p) live &= ~(red[p] & blue[p]);
        if (empty(live)) return pass;
    }
    throw std::runtime_error("a terminal cube survived the sweep bound");
}

int main(int argc,char** argv) {
    if(argc!=2) throw std::runtime_error("usage: verify traces-directory < raw-pins");
    int id;
    while(std::cin>>id) {
        Words seedRed{},seedBlue{};
        for(auto& x:seedRed) std::cin>>x;
        for(auto& x:seedBlue) std::cin>>x;
        if(!std::cin) return 2;
        auto file=std::filesystem::path(argv[1])/std::to_string(id);
        std::ifstream input(file,std::ios::binary);
        if(!input) throw std::runtime_error("absent trace");
        std::vector<unsigned char> trace{std::istreambuf_iterator<char>(input),{}};
        const int width=std::count(trace.begin(),trace.end(),255);
        if (!width || trace.size()!=std::size_t(2*width-1)) throw std::runtime_error("invalid node count");
        const int words=(width+63)/64;
        Planes red, blue;
        for(int p=0;p<length;++p) {
            red[p].assign(words,0);
            blue[p].assign(words,0);
            if ((seedRed[p/64]>>(p%64))&1) interval(red[p],0,width);
            if ((seedBlue[p/64]>>(p%64))&1) interval(blue[p],0,width);
        }
        std::size_t cursor=0;
        if(fill(trace,cursor,0,red,blue)!=width || cursor!=trace.size()) return 3;
        int maximum=0;
        for(int k=0;k<words;k+=4) maximum=std::max(maximum,closeBatch(red,blue,width,k));
        std::cout<<id<<' '<<width<<' '<<maximum<<" 0\n"<<std::flush;
    }
}
