#include <gmpxx.h>
#include <iostream>
#include <vector>

int main() {
    int d, poles_count, tilt;
    mpz_class base;
    if (!(std::cin >> d >> poles_count >> base >> tilt) || d < 1 || poles_count < 1)
        return 2;
    std::vector<mpz_class> coefficient(d+1), pole(poles_count), accum(poles_count,1);
    for (auto &x : coefficient) if (!(std::cin >> x)) return 2;
    for (auto &x : pole) if (!(std::cin >> x)) return 2;
    std::vector<mpz_class> newton(d+1);
    mpz_class scale=1;
    for (int order=1; order<=10000; ++order) {
        scale *= base;
        mpz_class pole_sum = 0, numerator_sum = 0;
        for (int j=0; j<poles_count; ++j) {
            accum[j] *= pole[j];
            pole_sum += accum[j];
        }
        if (order <= d) numerator_sum -= order*coefficient[order];
        for (int j=1; j<=d && j<order; ++j)
            mpz_submul(numerator_sum.get_mpz_t(),coefficient[j].get_mpz_t(),
                       newton[(order-j)%(d+1)].get_mpz_t());
        newton[order%(d+1)] = numerator_sum;
        mpz_class h = pole_sum-numerator_sum;
        if (h < 0) {
            // Integral bounds on the normalized cumulant, with outward rounding.
            mpz_class scaled = 1000000*h, lo;
            mpz_fdiv_q(lo.get_mpz_t(),scaled.get_mpz_t(),scale.get_mpz_t());
            std::cout << "tilt=" << tilt << " first_negative=" << order
                      << " H*1e6 in [" << lo << "," << lo+1 << ")"
                      << " preceding_orders=" << order-1 << '\n';
            return 0;
        }
        if (h==0) { std::cerr << "zero at " << order << '\n'; return 3; }
    }
    return 1;
}
