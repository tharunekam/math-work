#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using Word = std::uint64_t;
constexpr Word all = (Word{1} << 45) - 1;
constexpr std::array<unsigned,11> widths{1,4,5,7,12,14,16,18,20,22,23};
constexpr std::array<unsigned,11> capacities{1,3,4,5,8,9,10,11,12,13,14};
struct Row {Word left; Word right;};
std::vector<Row> progression_rows() {
    std::vector<Row> rows;
    for (int d=1;d<30;++d) for (int a=0;a+3*d<90;++a) {
        Row r{};
        for (int t=0;t<4;++t) {
            int i=a+t*d;
            if (i<45) r.left |= Word{1}<<i;
            else r.right |= Word{1}<<(i-45);
        }
        rows.push_back(r);
    }
    return rows;
}
std::array<unsigned char,1<<20> ranks;
unsigned interval_bound(Word available) {
    std::array<unsigned,46> cost;
    cost.fill(46);
    cost[0]=0;
    for(unsigned i=0;i<45;++i) {
        unsigned tail=(available>>i)&((1u<<20)-1);
        for(unsigned width=1;width<=20 && i+width<=45;++width){
            unsigned piece=tail&((1u<<width)-1);
            cost[i+width]=std::min(cost[i+width],cost[i]+ranks[piece]);
        }
    }
    return cost[45];
}
bool witness(const std::vector<Word>& original,Word undecided,Word selected,unsigned upper,Word& found) {
    Word blocked=0;
    for(Word e:original) {
        if(e&~(selected|undecided)) continue;
        Word residual=e&~selected;
        if(!residual) throw std::runtime_error("selected progression");
        if(std::has_single_bit(residual)) blocked|=residual;
    }
    undecided&=~blocked;
    if(std::popcount(selected)>=upper) { found=selected; return true; }
    if(interval_bound(undecided|selected)<upper)return false;
    if(!undecided)return false;
    std::array<unsigned,45> priority{};
    for(Word e:original) {
        if(e&~(undecided|selected)) continue;
        Word rem=e&~selected;
        unsigned weight=1u<<(3*(4-std::popcount(rem)));
        while(rem) { priority[std::countr_zero(rem)]+=weight; rem&=rem-1; }
    }
    unsigned point=std::countr_zero(undecided);
    for(Word r=undecided;r;r&=r-1) {
        unsigned j=std::countr_zero(r);
        if(priority[j]>priority[point]) point=j;
    }

    Word bit=Word{1}<<point;
    return witness(original,undecided^bit,selected|bit,upper,found) || witness(original,undecided^bit,selected,upper,found);
}
int main(int argc,char** argv){
    if(argc!=2 && argc!=3)throw std::runtime_error("supply the 20-bit capacity table");
    std::ifstream bin(argv[1],std::ios::binary);
    if(!bin.read(reinterpret_cast<char*>(ranks.data()),ranks.size())||bin.peek()!=std::char_traits<char>::eof())throw std::runtime_error("rank table size");
    bool maximum = argc == 3;
    if(maximum && std::string(argv[2])!="--maximum") throw std::runtime_error("unrecognized mode");
    std::ios::sync_with_stdio(false);
    const auto allRows=progression_rows();
    Word fixed;unsigned upper;
    while(std::cin>>fixed>>upper) {
        if(fixed>all || upper>45) throw std::runtime_error("input width");
        std::vector<Word> rows;
        for(Row r:allRows) if((r.left&fixed)==r.left){
            if(!r.right)throw std::runtime_error("left progression");
            rows.push_back(r.right);
        }
        Word found=0;
        if(maximum){
            while(!witness(rows,all,0,upper,found)){
                if(!upper)throw std::runtime_error("empty set must be free");
                --upper;
            }
        }else if(!witness(rows,all,0,upper,found))throw std::runtime_error("no witness");
        std::cout<<fixed<<" "<<upper<<" "<<found<<"\n";
    }
    if(!std::cin.eof()) throw std::runtime_error("malformed input");
}
