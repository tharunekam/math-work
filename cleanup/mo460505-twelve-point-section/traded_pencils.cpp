#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using Mask = unsigned __int128;
using Columns = std::uint32_t;
constexpr Mask bit(int i) { return Mask{1} << i; }
using Factors = std::array<std::array<Columns,7>,13>;
using Section = std::array<Columns,26>;

struct Option { Columns covers; Mask block; };
struct Candidate { Mask blocks; Columns singles; };
using Choices = std::array<std::vector<Option>,27>;

void exact_cover(Columns remaining, const Choices& by_column, Mask blocks,
                 const std::vector<Mask>& single_bits, std::vector<Candidate>& result) {
    if (!remaining) {
        Columns occupied = 0;
        for (std::size_t i=0; i<single_bits.size(); ++i)
            if (blocks & single_bits[i]) occupied |= Columns{1} << i;
        result.push_back({blocks,occupied});
        return;
    }
    auto best = by_column.end();
    int minimum = 8;
    for (Columns scan=remaining; scan; scan &= scan-1) {
        const auto row = by_column.begin() + std::countr_zero(scan);
        int count = 0;
        for (const auto& option : *row)
            if ((option.covers & remaining) == option.covers) ++count;
        if (count == 0) return;
        if (count < minimum || best == by_column.end()) {
            best = row;
            minimum = count;
            if (count == 1) break;
        }
    }
    for (const auto& o : *best)
        if ((o.covers & remaining) == o.covers)
            exact_cover(remaining ^ o.covers,by_column,blocks | o.block,single_bits,result);
}

void append_traces(Columns line_colors, Mask line_ids, bool ordinary,
                   Columns vertices, const Factors& fibers, int special,
                   const std::vector<Mask>& double_secants, std::vector<Candidate>& result) {
    if (line_colors & (1u << special)) return;
    const Columns rows = ((1u<<13)-1) ^ (line_colors | (1u<<special));
    Choices by_column;
    for (int s=0;s<13;++s) if (rows & (1u<<s)) {
        for (int j=0;j<7;++j) {
            const auto fiber = fibers[s][j];
            if (ordinary && std::popcount(fiber)!=2) continue;
            const Columns cover = (1u<<(14+s)) | fiber;
            for (Columns scan=cover; scan; scan &= scan-1)
                by_column[std::countr_zero(scan)].push_back({cover,bit(7*s+j)});
        }
    }
    exact_cover(vertices | (rows<<14),by_column,line_ids,double_secants,result);
}

bool fill_exceptional(Columns remaining, Mask occupied,
                      const std::array<std::vector<Candidate>,24>& by_double,
                      std::vector<Mask>& solution) {
    if (!remaining) return true;
    auto best = by_double.end();
    int smallest = -1;
    for (Columns scan=remaining; scan; scan &= scan-1) {
        auto row = by_double.begin()+std::countr_zero(scan);
        int count=0;
        for (const auto& c : *row) if (!(c.blocks & occupied)) ++count;
        if (!count) return false;
        if (smallest < 0 || count < smallest) {best=row; smallest=count;}
    }
    for (const auto& c : *best) if (!(c.blocks & occupied)) {
        solution.push_back(c.blocks);
        if (fill_exceptional(remaining ^ c.singles,occupied | c.blocks,by_double,solution))
            return true;
        solution.pop_back();
    }
    return false;
}

std::string hex_mask(Mask value) {
    std::ostringstream os;
    const auto high = static_cast<std::uint64_t>(value>>64);
    const auto low = static_cast<std::uint64_t>(value);
    os << std::hex;
    if (high) os << high << std::setfill('0') << std::setw(16);
    os << low;
    return os.str();
}

int main() {
    int id, h1, h2;
    while (std::cin >> id >> h1 >> h2) {
        const Columns vertices = ((1u<<14)-1) ^ ((1u<<h1) | (1u<<h2));
        Factors fibers;
        int special=-1;
        std::vector<Mask> singles;
        for (int s=0;s<13;++s) for (int j=0;j<7;++j) {
            int a,b;
            if (!(std::cin>>a>>b)) return 2;
            auto& row = fibers[s][j];
            row = ((1u<<a) | (1u<<b)) & vertices;
            if (!row) special=s;
            if (std::popcount(row)==1) singles.push_back(bit(7*s+j));
        }
        Section lines;
        for (auto& line : lines) {
            int a,b,c;
            if (!(std::cin>>a>>b>>c)) return 2;
            line=(1u<<a)|(1u<<b)|(1u<<c);
        }
        if (special<0 || singles.size()!=24) return 3;
        std::vector<Candidate> exceptional, ordinary;
        for (int i=0;i<26;++i) {
            append_traces(lines[i],bit(91+i),false,vertices,fibers,special,singles,exceptional);
            for (int j=0;j<i;++j) if (!(lines[i]&lines[j]))
                append_traces(lines[i]|lines[j],bit(91+i)|bit(91+j),true,vertices,
                              fibers,special,singles,ordinary);
        }
        std::array<std::vector<Candidate>,24> by_double;
        for (const auto& c : exceptional) {
            if (std::popcount(c.singles)!=6) return 4;
            for (Columns scan=c.singles;scan;scan &= scan-1)
                by_double[std::countr_zero(scan)].push_back(c);
        }
        std::vector<Mask> solution;
        for (const auto& c : ordinary) {
            solution = {c.blocks};
            if (fill_exceptional((1u<<24)-1,c.blocks,by_double,solution)) break;
            solution.clear();
        }
        std::cout << id << ' ' << ordinary.size() << ' ' << exceptional.size();
        for (auto witness : solution) std::cout << ' ' << hex_mask(witness);
        std::cout << '\n';
    }
}
