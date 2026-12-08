// Williams p+1 stage I with P=51, Q=1. All residues are canonical modulo n.
#include <gmpxx.h>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <unistd.h>
#include <iostream>
#include <stdexcept>
#include <string>

mpz_class reduce(mpz_class x, const mpz_class& n) {
    mpz_mod(x.get_mpz_t(), x.get_mpz_t(), n.get_mpz_t());
    return x;
}

// For the trace recurrence V_0=2, V_1=P, V_{j+2}=P V_{j+1}-V_j,
// V_{2j}=V_j^2-2 and V_{2j+1}=V_j V_{j+1}-P.
mpz_class lucas(const mpz_class& p, const mpz_class& index, const mpz_class& n) {
    if (index == 0) return reduce(2, n);
    mpz_class a = reduce(p, n), b = reduce(a*a - 2, n);
    for (long i = static_cast<long>(mpz_sizeinbase(index.get_mpz_t(), 2))-2; i >= 0; --i) {
        mpz_class middle = reduce(a*b - p, n);
        if (mpz_tstbit(index.get_mpz_t(), i)) {
            b = reduce(b*b - 2, n);
            a = middle;
        } else {
            a = reduce(a*a - 2, n);
            b = middle;
        }
    }
    return a;
}

// Independent binary exponentiation of T in (Z/nZ)[T]/(T^2-P*T+1).
// If T^j=u+v*T then its trace is 2*u+P*v.
mpz_class quadratic_trace(const mpz_class& p, const mpz_class& index, const mpz_class& n) {
    mpz_class u=1, v=0;
    for (long i = static_cast<long>(mpz_sizeinbase(index.get_mpz_t(), 2))-1; i >= 0; --i) {
        const mpz_class vv = reduce(v*v, n);
        mpz_class nu = reduce(u*u - vv, n);
        mpz_class nv = reduce(2*u*v + p*vv, n);
        if (mpz_tstbit(index.get_mpz_t(), i)) {
            u = reduce(-nv, n);
            v = reduce(nu + p*nv, n);
        } else {
            u = nu;
            v = nv;
        }
    }
    return reduce(2*u + p*v, n);
}

mpz_class common_divisor(const mpz_class& a, const mpz_class& n) {
    mpz_class g;
    mpz_gcd(g.get_mpz_t(), a.get_mpz_t(), n.get_mpz_t());
    return g;
}

mpz_class extend_lcm(mpz_class exponent, unsigned previous, unsigned bound) {
    for (unsigned k=previous+1; k<=bound; ++k)
        mpz_lcm_ui(exponent.get_mpz_t(), exponent.get_mpz_t(), k);
    return exponent;
}

void self_test() {
    for (unsigned n : {8u,19u,53u,97u,143u}) {
        for (unsigned p : {0u,1u,2u,3u,51u}) {
            mpz_class a=2%n, b=p%n;
            for (unsigned k=0; k<=100; ++k) {
                if (lucas(p,k,n) != a || quadratic_trace(p,k,n) != a)
                    throw std::runtime_error("linear recurrence mismatch");
                mpz_class next=reduce(p*b-a,n);
                a=b;
                b=next;
            }
        }
    }
    const auto e64=extend_lcm(1,0,64);
    const auto e256=extend_lcm(e64,64,256);
    const mpz_class n=347*8423;
    if (common_divisor(lucas(51,e64,n)-2,n) != 1 ||
        common_divisor(lucas(51,e256,n)-2,n) != 347 ||
        lucas(lucas(51,e64,n),e256/e64,n) != quadratic_trace(51,e256,n))
        throw std::runtime_error("bounded stage and composition controls failed");
    if (common_divisor(lucas(51,e64,19*8423)-2,19*8423) != 19 ||
        common_divisor(lucas(51,extend_lcm(1,0,4096),8423*32843)-2,8423*32843) != 1)
        throw std::runtime_error("positive or negative control failed");
    std::cout << "linear_and_quadratic_controls=2525 positive_B64=19 "
                 "transition_B64=1 transition_B256=347 negative_B4096=1\n";
}

// Publish a complete base-16 checkpoint with a trailing LF, even if a previous run exists.
void export_trace(const std::string& path, const mpz_class& trace) {
    std::string temporary = path + ".tmp.XXXXXX";
    const int fd = mkstemp(temporary.data());
    if (fd < 0) throw std::runtime_error("cannot create trace checkpoint");
    std::FILE* output = fdopen(fd, "wb");
    if (!output) {
        close(fd);
        std::remove(temporary.c_str());
        throw std::runtime_error("cannot open trace checkpoint");
    }
    const bool wrote = mpz_out_str(output, 16, trace.get_mpz_t()) > 0 &&
                       std::fputc('\n', output) != EOF;
    const bool closed = std::fclose(output) == 0;
    if (!wrote || !closed || std::rename(temporary.c_str(), path.c_str()) != 0) {
        std::remove(temporary.c_str());
        throw std::runtime_error("cannot publish trace checkpoint");
    }
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--self-test") { self_test(); return 0; }
    const bool save = argc == 3 && std::string(argv[1]) == "--export-stage1";
    if (argc != 1 && !save) {
        std::cerr << "usage: lucas-plus [--self-test | --export-stage1 FILE]\n";
        return 2;
    }
    mpz_class n;
    mpz_ui_pow_ui(n.get_mpz_t(),53,262144);
    n=(n+1)/2;
    const auto discriminant_gcd=common_divisor(51*51-4,n);
    if (discriminant_gcd!=1) throw std::runtime_error("discriminant is nonunit");
    std::cout << "GMP=" << gmp_version << " P=51 Q=1 D=2597 gcd_D_N=" << discriminant_gcd
              << " N_bits=" << mpz_sizeinbase(n.get_mpz_t(),2) << std::endl;
    mpz_class previous=1, trace=51;
    unsigned old_bound=0;
    for (unsigned b : std::array<unsigned,4>{64,256,1024,4096}) {
        const auto exponent=extend_lcm(previous,old_bound,b);
        const mpz_class increment=exponent/previous;
        if (increment*previous!=exponent) throw std::runtime_error("inexact increment");
        trace=lucas(trace,increment,n); // V_a(V_b(P)) = V_ab(P).
        if (b==64 && trace!=quadratic_trace(51,exponent,n))
            throw std::runtime_error("full-modulus quadratic-algebra check failed");
        const auto g=common_divisor(trace-2,n);
        std::cout << "B=" << b << " exponent_bits=" << mpz_sizeinbase(exponent.get_mpz_t(),2)
                  << " trace_mod_1000000007=" << mpz_fdiv_ui(trace.get_mpz_t(),1000000007)
                  << " gcd=";
        if (g==n) std::cout << "whole_modulus";
        else if (g==1) std::cout << 1;
        else std::cout << "proper_factor_hex_" << g.get_str(16);
        if (b==64) std::cout << " independent_quadratic_trace=matched";
        std::cout << std::endl;
        previous=exponent;
        old_bound=b;
    }
    if (save) export_trace(argv[2], trace);
    return 0;
}
