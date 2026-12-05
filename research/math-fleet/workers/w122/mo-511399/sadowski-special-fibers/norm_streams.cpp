#include <gmpxx.h>
#include <cstdint>
#include <iostream>

int main() {
    mpz_class D, k, limit;
    if (!(std::cin >> D >> k >> limit) || D <= 0 || k <= 0 || limit < k) return 1;
    mpz_class h, vmax;
    mpz_sqrt(h.get_mpz_t(), D.get_mpz_t());
    if (h*h == D) return 2;
    vmax = (limit*limit - k*k) / D;
    mpz_sqrt(vmax.get_mpz_t(), vmax.get_mpz_t());
    mpz_class M, z;
    const unsigned long prime = 65521;
    const std::uint64_t dm = mpz_fdiv_ui(D.get_mpz_t(), prime);
    while (std::cin >> M >> z) {
        if (M < 1 || (z*z-D)%M != 0) return 3;
        mpz_class r;
        mpz_sqrt(r.get_mpz_t(), M.get_mpz_t());
        if (r*r != M || k%r != 0) return 4;
        mpz_class g=k/r, maxq=vmax/g, P=-z, Q=M;
        mpz_class p0=0, p1=1, q0=1, q1=0, p, q, t, tmp, U;
        std::uint64_t pm0=0, pm1=1, qm0=1, qm1=0;
        const std::uint64_t mm=mpz_fdiv_ui(M.get_mpz_t(),prime), zm=mpz_fdiv_ui(z.get_mpz_t(),prime);
        while (true) {
            tmp=P+h+(Q<0 ? 1:0);
            mpz_fdiv_q(t.get_mpz_t(),tmp.get_mpz_t(),Q.get_mpz_t());
            q=t*q1+q0;
            if (q>maxq) break;
            p=t*p1+p0;
            const std::uint64_t tm=mpz_fdiv_ui(t.get_mpz_t(),prime);
            const std::uint64_t pm=(tm*pm1+pm0)%prime, qm=(tm*qm1+qm0)%prime;
            const std::uint64_t um=(mm*pm+zm*qm)%prime;
            if ((um*um)%prime == (dm*qm*qm+mm)%prime) {
                U=M*p+z*q;
                if (U>0 && U*g<=limit && U*U-D*q*q==M) std::cout << g*U << ' ' << g*q << '\n';
            }
            P=t*Q-P; tmp=D-P*P;
            if (!mpz_divisible_p(tmp.get_mpz_t(),Q.get_mpz_t())) return 5;
            mpz_divexact(Q.get_mpz_t(),tmp.get_mpz_t(),Q.get_mpz_t());
            swap(p0,p1);swap(p1,p);swap(q0,q1);swap(q1,q);
            pm0=pm1;pm1=pm;qm0=qm1;qm1=qm;
        }
    }
    return std::cin.eof() ? 0 : 6;
}
