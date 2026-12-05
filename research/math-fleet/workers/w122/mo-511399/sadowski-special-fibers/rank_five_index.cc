#include <eclib/interface.h>
#include <eclib/curve.h>
#include <eclib/points.h>
#include <eclib/cperiods.h>
#include <eclib/curvemod.h>
#include <eclib/pointsmod.h>
#include <eclib/saturate.h>
#include <iostream>
#include <vector>

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    const long precision = std::stol(argv[1]);
    set_precision(precision);
    initprimes("PRIMES", 0);
    bigint a2, a4, a6;
    if (!(std::cin >> a2 >> a4 >> a6)) return 3;
    Curvedata original(bigint(0), a2, bigint(0), a4, a6, 0);
    bigint u, r, s, t;
    Curvedata minimal = original.minimalize(u,r,s,t);
    std::cout << "Minimal model " << (Curve)minimal << std::endl;
    std::vector<Point> basis;
    for (int i = 0; i < 5; ++i) {
        bigint x,y,z;
        if (!(std::cin >> x >> y >> z)) return 4;
        Point on_original(original,x,y,z);
        if (!on_original.isvalid()) return 5;
        Point on_minimal = transform(on_original,&minimal,u,r,s,t);
        if (!on_minimal.isvalid()) return 6;
        basis.push_back(on_minimal);
        std::cout << "Generator " << i+1 << " = " << on_minimal << std::endl;
    }
    saturator sieve(&minimal,1,2);
    sieve.set_points(basis);
    bigint bound = sieve.get_index_bound();
    std::cout << "EGR_INDEX_BOUND " << bound << std::endl;
    // Separate the expensive finite sieves from the height-bound measurement.
    // The independently checked PARI run already covers all primes below 1000.
    if (bound > 10000) return 0;
    std::vector<long> failed;
    long gain = 0;
    const int ok = sieve.saturate(failed,gain,-1,1000,25);
    std::cout << "SATURATION_ABOVE_999 ok=" << ok << " gain=" << gain << " unresolved=";
    for (long p: failed) std::cout << " " << p;
    std::cout << std::endl;
    if (ok && gain > 1) std::cout << "ENLARGED_BASIS " << sieve.getgens() << std::endl;
    return ok && failed.empty() ? 0 : 7;
}
