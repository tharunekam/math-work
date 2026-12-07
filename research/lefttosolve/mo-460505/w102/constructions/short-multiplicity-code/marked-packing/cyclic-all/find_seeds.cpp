#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

// Each input supplies the 72 four-point masks for one labelled packing.
int main() {
    using U = std::uint32_t;
    std::array<U,72> blocks;
    while(std::cin >> blocks[0]) {
        for(int i=1;i<72;i++) std::cin >> blocks[i];
        U bestSeed=0, bestClosure=0;
        int mostBlocks=-1;
        bool found=false;
        for(int a=1;a<28 && !found;a++)
        for(int b=a+1;b<29 && !found;b++)
        for(int c=b+1;c<30 && !found;c++)
        for(int d=c+1;d<31 && !found;d++)
        for(int e=d+1;e<32 && !found;e++) {
            U seed=1U|(1U<<a)|(1U<<b)|(1U<<c)|(1U<<d)|(1U<<e);
            U reached=seed, prior;
            do {
                prior=reached;
                for(U block:blocks) {
                    U missing=block & ~reached;
                    if(std::has_single_bit(missing)) reached |= missing;
                }
            } while(prior != reached);
            int inside=std::count_if(blocks.begin(),blocks.end(),[&](U m){return (m & reached)==m;});
            if(inside>mostBlocks) {
                mostBlocks=inside;bestSeed=seed;bestClosure=reached;
            }
            found=(inside==72);
        }
        std::cout << bestSeed << " " << bestClosure << " " << mostBlocks << std::endl;
    }
}
