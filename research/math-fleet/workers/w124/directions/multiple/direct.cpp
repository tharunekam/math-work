#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Word = std::uint64_t;
constexpr int lineCount = 160;
struct Census {
    std::array<std::vector<int>,60> choices;
    std::array<Word,lineCount> pairs{};
    std::array<int,lineCount> cut{};
    std::array<std::array<int,5>,lineCount+1> choose{};
    std::array<std::vector<unsigned char>,5> seen;
    std::array<int,20> selected{};
    unsigned nodes = 0, systems = 0;

    Census() {
        std::array<std::array<int,12>,12> col{};
        int next = 0;
        for(int x=0; x<12; ++x) for(int y=x+1; y<12; ++y)
            if(x/2!=y/2) col[x][y]=next++;
        assert(next==60);
        int id=0;
        for(int x=0; x<12; ++x) for(int y=x+1; y<12; ++y) for(int z=y+1; z<12; ++z) {
            if(x/2==y/2 || y/2==z/2) continue;
            for(int c : {col[x][y],col[x][z],col[y][z]}) {
                pairs[id] |= Word(1)<<c;
                choices[c].push_back(id);
            }
            int support = (1<<(x/2)) | (1<<(y/2)) | (1<<(z/2));
            cut[id++] = std::min(support,63^support);
        }
        assert(id==lineCount);
        for(int n=0; n<=lineCount; ++n) {
            choose[n][0]=1;
            for(int j=1; j<=4 && j<=n; ++j) choose[n][j]=choose[n-1][j]+choose[n-1][j-1];
        }
        for(int j=2; j<=4; ++j) seen[j].resize(choose[lineCount][j]);
    }
    void record() {
        ++systems;
        auto rows=selected;
        std::sort(rows.begin(),rows.end());
        for(int d=0; d<20; ++d) for(int c=0; c<d; ++c) {
            seen[2][choose[rows[d]][2]+rows[c]]=1;
            for(int b=0; b<c; ++b) {
                seen[3][choose[rows[d]][3]+choose[rows[c]][2]+rows[b]]=1;
                int offset=choose[rows[d]][4]+choose[rows[c]][3]+choose[rows[b]][2];
                for(int a=0; a<b; ++a) seen[4][offset+rows[a]]=1;
            }
        }
    }
    void extend(Word uncovered,int depth) {
        ++nodes;
        if(!uncovered) { assert(depth==20); record(); return; }
        int fewest=9;
        std::array<int,8> best{};
        for(Word m=uncovered; m; m&=m-1) {
            std::array<int,8> feasible{};
            int count=0;
            for(int l : choices[std::countr_zero(m)])
                if((pairs[l]&uncovered)==pairs[l]) feasible[count++]=l;
            if(!count) return;
            if(count<fewest) { fewest=count; best=feasible; }
        }
        for(int i=0; i<fewest; ++i) {
            selected[depth]=best[i];
            extend(uncovered^pairs[best[i]], depth+1);
        }
    }
    void compare() const {
        unsigned legal2=0, legal3=0, good3=0, triplewise4=0, good4=0;
        std::vector<std::array<int,4>> witnesses;
        for(int d=0; d<lineCount; ++d) for(int c=0; c<d; ++c) {
            bool legal=(pairs[c]&pairs[d])==0;
            assert(bool(seen[2][choose[d][2]+c])==legal);
            if(!legal) continue;
            ++legal2;
            for(int b=0; b<c; ++b) {
                if(pairs[b]&(pairs[c]|pairs[d])) continue;
                ++legal3;
                bool embeds=seen[3][choose[d][3]+choose[c][2]+b];
                assert(embeds==!(cut[b]==cut[c] && cut[c]==cut[d]));
                if(!embeds) continue;
                ++good3;
                for(int a=0; a<b; ++a) {
                    if(pairs[a]&(pairs[b]|pairs[c]|pairs[d])) continue;
                    if(!seen[3][choose[d][3]+choose[c][2]+a] ||
                       !seen[3][choose[d][3]+choose[b][2]+a] ||
                       !seen[3][choose[c][3]+choose[b][2]+a]) continue;
                    ++triplewise4;
                    if(seen[4][choose[d][4]+choose[c][3]+choose[b][2]+a]) ++good4;
                    else if(witnesses.empty()) witnesses.push_back({a,b,c,d});
                }
            }
        }
        std::cout<<"{\"search_nodes\":"<<nodes<<",\"rooted_systems\":"<<systems
                 <<",\"pairs\":"<<legal2<<",\"pairwise_compatible_triples\":"<<legal3
                 <<",\"embedded_triples\":"<<good3<<",\"triplewise_extendible_four\":"<<triplewise4
                 <<",\"embedded_four\":"<<good4<<",\"first_obstruction\":[";
        if(!witnesses.empty()) for(int i=0;i<4;++i) std::cout<<(i?",":"")<<witnesses[0][i];
        std::cout<<"]}\n";
    }
};
int main() {
    Census census;
    census.extend((Word(1)<<60)-1,0);
    assert(census.systems==115200);
    census.compare();
}
