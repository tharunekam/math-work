#include <array>
#include <iostream>
#include <vector>
#include <gmpxx.h>

constexpr std::array<int, 23> primes = {
    7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139,
    151, 157, 163, 181, 193, 199, 211, 223
};
constexpr size_t count_primes = primes.size();

struct ReducedPoint {
    int x, y, z;
};
struct Point {
    mpz_class x, y, z; // pair (x/z, y/z), in increasing order of x/z
    std::array<ReducedPoint, count_primes> mod;
};

int cube_mod(const mpz_class &value, int p) {
    long v = mpz_fdiv_ui(value.get_mpz_t(), p);
    return int(v*v % p*v % p);
}

bool exact_cube(const mpq_class &value, mpq_class &root) {
    mpz_class a, b;
    if (!mpz_root(a.get_mpz_t(), value.get_num_mpz_t(), 3)
        || !mpz_root(b.get_mpz_t(), value.get_den_mpz_t(), 3)) return false;
    root = mpq_class(a,b);
    return true;
}

mpq_class cube(const mpq_class &x) { return x*x*x; }

int main() {
    std::ios::sync_with_stdio(false);
    std::array<std::vector<bool>, count_primes> cubes;
    for (size_t k=0; k<count_primes; ++k) {
        const int p=primes[k];
        cubes[k].resize(p);
        for (int a=0; a<p; ++a) cubes[k][a*a%p*a%p]=true;
    }
    long long groups=0, point_count=0, pairs=0, screened=0, four=0, five=0;
    mpz_class gap;
    size_t n;
    while (std::cin >> gap >> n) {
        ++groups; point_count += n;
        std::array<int,count_primes> d;
        for (size_t k=0;k<count_primes;++k) d[k]=mpz_fdiv_ui(gap.get_mpz_t(),primes[k]);
        std::vector<Point> points(n);
        for (auto &v:points) {
            if (!(std::cin>>v.x>>v.y>>v.z)) return 2;
            for (size_t k=0;k<count_primes;++k) {
                int p=primes[k];
                v.mod[k]={cube_mod(v.x,p),cube_mod(v.y,p),cube_mod(v.z,p)};
            }
        }
        for (size_t i=1;i<n;++i) for (size_t j=0;j<i;++j) {
            ++pairs;
            auto &hi=points[i]; auto &lo=points[j];
            bool survives=true;
            for (size_t k=0;k<count_primes;++k) {
                const auto a=hi.mod[k], b=lo.mod[k]; const int p=primes[k];
                int numerator=(d[k]*b.z%p*b.z%p*a.y + b.x*b.y%p*a.z)%p;
                if (!cubes[k][numerator]) {survives=false; break;}
            }
            if (!survives) continue;
            ++screened;
            mpq_class x(hi.x,hi.z), y(hi.y,hi.z), u(lo.x,lo.z), v(lo.y,lo.z);
            mpq_class t=y/u, third_lower=v/t, third_upper;
            if (!exact_cube(cube(third_lower)+gap,third_upper)) continue;
            ++four;
            mpq_class fourth_upper;
            const bool completed=exact_cube(cube(third_upper/t)+gap,fourth_upper);
            if (completed) ++five;
            std::cout<<(completed?"FIVE ":"FOUR ")<<gap<<" "<<x<<" "<<y<<" "<<u<<" "<<v
                     <<" "<<t<<" "<<third_upper;
            if (completed) std::cout<<" "<<fourth_upper;
            std::cout<<"\n";
        }
    }
    if (!std::cin.eof()) return 3;
    std::cout<<"groups="<<groups<<" positive_points="<<point_count<<" pairs="<<pairs
             <<" modular_survivors="<<screened<<" exact_four="<<four<<" exact_five="<<five<<"\n";
}
