#include "oracle.hpp"
#include <fstream>
#include <iostream>

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream source(argv[1]);
    int horizon, prime, generator;
    Integer multiplier, rotation, limit;
    if (!(source >> horizon >> prime >> generator >> multiplier >> rotation >> limit)) return 2;
    if (horizon != 15) return 2;
    Ruzsa field(prime, generator, multiplier, rotation);
    OracleRuler ruler(field);
    Integer mark;
    while (source >> mark) if (mark < 0 || mark > limit || !ruler.add_extra(mark)) return 1;
    if (!source.eof()) return 2;
    for (Integer shift = 0; shift <= limit; shift += field.modulus) {
        for (auto [residue, exponent] : field.residues) {
            Integer candidate = shift + residue;
            if (candidate > limit) break;
            ruler.add_lift(candidate, exponent);
        }
    }
    std::sort(ruler.marks.begin(), ruler.marks.end());
    if (ruler.marks.size() < 32769) return 1;
    for (std::size_t i = 0; i < 32769; ++i) std::cout << ruler.marks[i] << '\n';
}
