#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <set>
#include <sstream>
#include <string>

int main(int argc, char** argv) {
    if(argc!=9) return 2;
    const unsigned c=std::stoul(argv[1]),d=std::stoul(argv[2]),l0=std::stoul(argv[3]),step=std::stoul(argv[4]);
    const unsigned min_length=std::stoul(argv[5]),max_length=std::stoul(argv[6]);
    std::ifstream sieve(argv[7]);
    std::ifstream saved(argv[8]);
    std::set<unsigned> done;
    std::string line;
    while(std::getline(saved,line)) {
        std::istringstream row(line);
        unsigned t;
        if(row>>t) done.insert(t);
    }
    std::ofstream out(argv[8],std::ios::app);
    if(!sieve || !out) return 2;
    std::getline(sieve,line);
    while(std::getline(sieve,line)) {
        unsigned t,factor;
        std::istringstream row(line);
        if(!(row>>t>>factor) || factor || done.count(t)) continue;
        unsigned l=l0+t*step;
        if(l<min_length || l>max_length)continue;
        mpz_class power,q,numerator,exp,rem;
        mpz_ui_pow_ui(power.get_mpz_t(),10,l);
        numerator=10*c*power+1;
        if(!mpz_divisible_ui_p(numerator.get_mpz_t(),d))return 3;
        mpz_divexact_ui(q.get_mpz_t(),numerator.get_mpz_t(),d);
        if(!(q<power && 10*q>=power))return 4;
        exp=q-1;
        mpz_class base=2;
        mpz_powm(rem.get_mpz_t(),base.get_mpz_t(),exp.get_mpz_t(),q.get_mpz_t());
        if(rem!=1) {
            out<<t<<" "<<l<<" COMPOSITE fermat_base=2 remainder_mod_1000000007="
               <<mpz_fdiv_ui(rem.get_mpz_t(),1000000007)<<"\n"<<std::flush;
        } else {
            int status=mpz_probab_prime_p(q.get_mpz_t(),40);
            out<<t<<" "<<l<<" FERMAT_PASS gmp_primality_code="<<status<<"\n"<<std::flush;
            if(status>0){
                std::cout<<"PRIME_CANDIDATE t="<<t<<" digits="<<l<<"\n"<<std::flush;
                return 0;
            }
        }
    }
}
