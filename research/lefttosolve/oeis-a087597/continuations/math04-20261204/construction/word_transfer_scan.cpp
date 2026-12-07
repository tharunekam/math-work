#include <cmath>
#include <cstdint>
#include <iostream>
using Wide = __uint128_t;

Wide decimalDifference(Wide n) {
    Wide total = 0, place = 1;
    unsigned low = n % 10;
    for (n /= 10; n; n /= 10) {
        unsigned high = n % 10;
        total += (low > high ? low - high : high - low) * place;
        low = high;
        place *= 10;
    }
    return total;
}

Wide transfer(Wide m, Wide multiplier) {
    return ((8 * m + 1) * multiplier * multiplier - 1) / 8;
}

int main() {
    unsigned long long attempts = 0, affineMaps = 0, allMaps = 0;
    for (unsigned m = 1, decimalScale = 10; m <= 100000; ++m) {
        if (m == decimalScale) decimalScale *= 10;
        Wide d = decimalDifference(m);
        for (int h = -1; h <= 1; ++h) {
            unsigned long long q = h == -1 ? decimalScale / 10 :
                                   h == 1 ? 10 * decimalScale : decimalScale;
            if (q < 100) continue;
            for (unsigned a : {1,2,3,4,5,6,7,8,9,10,11,12,16,20}) {
                for (int s : {-1,1}) {
                    Wide multiplier = a * q + s;
                    Wide mNext = transfer(m, multiplier), dNext = decimalDifference(mNext);
                    Wide numerator = 8 * dNext + 1, denominator = 8 * d + 1;
                    ++attempts;
                    if (numerator % denominator) continue;
                    Wide quotient = numerator / denominator;
                    unsigned long long root = std::sqrt((long double)quotient);
                    while (Wide(root+1) * (root+1) <= quotient) ++root;
                    while (Wide(root) * root > quotient) --root;
                    if (Wide(root) * root != quotient) continue;
                    ++allMaps;
                    std::cout << "map m,d,h,a,s,out_multiplier " << m << " " << (long long)d << " " << h << " " << a << " " << s << " " << root << "\n";
                    if (root % q != 1 && root % q != q - 1) continue;
                    ++affineMaps;
                    if (affineMaps <= 50)
                        std::cout << m << " " << (long long)d << " " << h << " "
                                  << a << " " << s << " " << root << "\n";
                }
            }
        }
    }
    std::cout << "attempts=" << attempts << " affine_maps=" << affineMaps
              << " any_multiplier_maps=" << allMaps << "\n";
}
