// Compare every accepted rectangle against all actual anchor subset sizes.
#define main periodic_original_main
#include "periodic.cpp"
#undef main
#include <array>
#include <set>
int main() {
    int yes=0, no=0;
    for (int m=7; m<=95; ++m) {
        const Rectangle fast(m);
        for (int g=1; g<=160; ++g) {
            bool literal=false;
            for (int h=1;h<=5 && !literal;++h) {
                const int N=m+g-h;
                for (int a=2;a*a<=N && !literal;++a) {
                    if (N%a) continue;
                    const int b=N/a;
                    if (b+h>=m) continue;
                    bool valid=true;
                    for (int x=0;x<=a && valid;++x) for (int y=0;y<=b;++y) {
                        const std::array<bool,5> visible={true,x>0,y>0,x>1,y>1};
                        std::set<int> colors;
                        for (int t=0;t<5;++t) if (visible[t]) colors.insert(std::min(t,h-1));
                        if (static_cast<int>(colors.size())+x*y==m) { valid=false;break; }
                    }
                    if (valid) literal=true;
                }
            }
            const bool actual=fast.covers(g);
            // The optimized divisor condition may reject a rectangle which
            // works because small subsets see fewer than all h backgrounds.
            if(actual && !literal) return 1;
            actual ? ++yes : ++no;
        }
    }
    if (!Rectangle(780972).covers(389655420) || !Rectangle(780971).covers(389655420)) return 2;
    std::cout << yes << " verified positives, " << no << " rejected; both former obstructions repaired\n";
}
