// Enumerate all reduced signed divisor ratios m/n, then test
// (H/n + L/m) * (m-n) for a nonzero perfect square.
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using I = std::int64_t;
using W = __int128_t;
using U = __uint128_t;
using Factor = std::array<I, 3>;

constexpr int sieve_mod = 45045; // 9 * 5 * 7 * 11 * 13
std::array<bool, sieve_mod> allowed;
std::array<bool, 256> low_allowed;
std::uint64_t pairs = 0, survivors = 0;
std::vector<Factor> factors;
I id, L, H;

bool is_square(U val) {
    if (!low_allowed[static_cast<unsigned>(val) & 255U] ||
        !allowed[static_cast<unsigned>(val % sieve_mod)]) return false;
    U r = static_cast<U>(std::sqrt(static_cast<long double>(val)));
    while (r*r > val) --r;
    while ((r+1)*(r+1) <= val) ++r;
    return r*r == val;
}
void test(I m, I n, I l, I h) {
    if (m == n) return;
    const W z = (static_cast<W>(h)+l) * (static_cast<W>(m)-n);
    if (z > 0 && is_square(static_cast<U>(z))) {
        ++survivors;
        std::cout << id << ' ' << m << ' ' << n << '\n';
    }
}
void walk(std::size_t k, I m, I n, I l, I h) {
    if (k == factors.size()) {
        ++pairs;
        test(m,n,l,h);
        test(-m,n,-l,h);
        return;
    }
    auto [p,a,b] = factors[k];
    walk(k+1,m,n,l,h);
    I mm=m,ll=l;
    for (int e=0;e<a;++e) { mm*=p; ll/=p; walk(k+1,mm,n,ll,h); }
    I nn=n,hh=h;
    for (int e=0;e<b;++e) { nn*=p; hh/=p; walk(k+1,m,nn,l,hh); }
}
int main() {
    for (int i=0;i<sieve_mod;++i) allowed[static_cast<int>(static_cast<I>(i)*i%sieve_mod)]=true;
    for (int i=0;i<256;++i) low_allowed[(i*i)&255]=true;
    std::size_t nf;
    while (std::cin >> id >> L >> H >> nf) {
        if (L==0 || H==0 || std::abs(L)>=(I(1)<<61) || std::abs(H)>=(I(1)<<61)) return 2;
        factors.resize(nf);
        for (auto &f : factors) { if(!(std::cin>>f[0]>>f[1]>>f[2]) || f[0]<2) return 3; }
        pairs=survivors=0;
        walk(0,1,1,L,H);
        std::cerr << id << ' ' << pairs << ' ' << survivors << '\n';
    }
    return std::cin.eof()?0:4;
}
