#include <gmpxx.h>
#include <iostream>
#include <string>
#include <array>

struct Gaussian {
    mpz_class r,i;
};
int main() {
    unsigned bits, terms;
    mpz_class den;
    if (!(std::cin >> bits >> terms >> den)) return 1;
    std::array<Gaussian,7> q, prior;
    for (int j=1;j<=6;j++) std::cin >> q[j].r >> q[j].i;
    unsigned complex = 0;
    for (int j=1;j<=6;j++) if(q[j].i!=0) complex=1;
    mpz_class scale=1;
    scale <<= bits;
    prior[0]={scale,0};
    Gaussian even={scale,0}, odd={0,0},tmp;
    // Uniform normalized coefficients are rescaled by 2^bits. Each component
    // division truncates toward zero, introducing at most one scaled unit.
    std::array<Gaussian,7> q2,qj;
    for(int j=1;j<=6;j++){
        q2[j]={2*q[j].r,2*q[j].i};
        qj[j]={-j*q[j].r,-j*q[j].i};
    }
    for(unsigned n=1;n<terms;n++){
        Gaussian v={0,0};
        for (unsigned j=1;j<=6;j++){
            qj[j].r+=q2[j].r;
            if(complex) qj[j].i+=q2[j].i;
            if(j>n) continue;
            const Gaussian &b=prior[(n-j)%7];
            mpz_addmul(v.r.get_mpz_t(),qj[j].r.get_mpz_t(),b.r.get_mpz_t());
            if(complex){
                mpz_submul(v.r.get_mpz_t(),qj[j].i.get_mpz_t(),b.i.get_mpz_t());
                mpz_addmul(v.i.get_mpz_t(),qj[j].r.get_mpz_t(),b.i.get_mpz_t());
                mpz_addmul(v.i.get_mpz_t(),qj[j].i.get_mpz_t(),b.r.get_mpz_t());
            }
        }
        const mpz_class div = -den*(2*n);
        v.r/=div;
        if(complex)v.i/=div;
        auto &sum = (n%2==0) ? even : odd;
        unsigned k = n + (n%2==0 ? 1 : 2);
        mpz_tdiv_q_ui(tmp.r.get_mpz_t(),v.r.get_mpz_t(),k);
        sum.r+=tmp.r;
        if(complex){
            mpz_tdiv_q_ui(tmp.i.get_mpz_t(),v.i.get_mpz_t(),k);
            sum.i+=tmp.i;
        }
        prior[n%7]=std::move(v);
    }
    std::cout << even.r.get_str(16) << " " << even.i.get_str(16) << " "
              << odd.r.get_str(16) << " " << odd.i.get_str(16) << "\n";
}
