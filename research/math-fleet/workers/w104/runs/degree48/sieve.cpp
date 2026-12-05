// Inverse-base sieve in degree 48. Rows store actual full-field coordinates.
#include "model.hpp"

int main() {
    Model field;
    std::cerr << "eta=" << field.eta << " generator=" << field.generator
              << " torus_trace=" << field.c << std::endl;

    std::vector<U> h(q / 2 + 1);
    h[1] = field.c;
    for (U j = 2; j <= q / 2; ++j) h[j] = mul(field.c, h[j - 1]) ^ h[j - 2];
    require(h[q / 2] == (mul(field.c, h[q / 2]) ^ h[q / 2 - 1]), "bad Dickson reflection");

    // One interior inverse pair occurs iff tr(1/b)=0; add the boundary pair at b=1.
    // The lookup key is b². Its inverse has the same absolute trace as 1/b.
    std::vector<uint8_t> base(q), count(q);
    U value = 1, reciprocal = 1;
    const U inverse_two = power(2, q - 2);
    for (U j = 0; j < mask; ++j) {
        base[value] = !__builtin_parity(field.trace_mask & reciprocal);
        value = mul(value, 2);
        reciprocal = mul(reciprocal, inverse_two);
    }
    require(value == 1 && reciprocal == 1 && base[1] == 1, "bad inverse table");
    ++base[1];

    std::vector<U> touched;
    touched.reserve(1 << 16);
    U candidates = 0, survived = 0;
    V trials = 0;
    std::cout << "s,r,d,status,output,x0,x1,x2,pairs_tested\n";
    for (U r = 1; r <= q / 2; ++r) {
        if ((r % 257 != 1 && r % 257 != 256) || std::gcd(r, order) != 1) continue;
        ++candidates;
        V d = mask - 1 + V(mask) * (V((r + order - (mask - 1)) % order) * (q / 2) % order);
        require(d % mask == mask - 1 && d % order == r, "bad normalized residue");
        U pos = 0, last = 0, target = 0;
        for (U j = 1; j <= q / 2; ++j) {
            pos += r;
            if (pos >= order) pos -= order;
            U b2 = mul(h[j], h[std::min(pos, order - pos)]);
            if (base[b2] + count[b2] == 2) {
                last = j;
                target = b2;
                break;
            }
            if (!count[b2] && touched.size() < q / 16) touched.push_back(b2);
            ++count[b2];
        }
        if (last) {
            U b = power(target, q / 2);
            std::vector<V> inputs;
            if (base[target] == 2) inputs.push_back(0);
            if (base[target]) inputs.push_back(field.as_root(power(b, q - 2)) & ~U(1));
            pos = 0;
            for (U j = 1; j <= last; ++j) {
                pos += r;
                if (pos >= order) pos -= order;
                if (mul(h[j], h[std::min(pos, order - pos)]) == target) inputs.push_back(field.lift(j));
            }
            std::sort(inputs.begin(), inputs.end());
            require(inputs.size() == 3 && inputs[0] < inputs[1] && inputs[1] < inputs[2], "pair count mismatch");
            for (V x : inputs) require((field.epow(x, d) ^ field.epow(x ^ 1, d)) == b, "direct replay failed");
            std::cout << mask - 1 << ',' << r << ',' << d << ",6," << b << ','
                      << inputs[0] << ',' << inputs[1] << ',' << inputs[2] << ',' << last << '\n';
            trials += last;
        } else {
            ++survived;
            trials += q / 2;
            std::cout << mask - 1 << ',' << r << ',' << d << ",survives,,,,," << q / 2 << '\n';
        }
        // Typical rows stop after a small fraction of the field. Only the rare
        // long scans pay for clearing the full count table.
        if (touched.size() == q / 16) std::fill(count.begin(), count.end(), 0);
        else for (U key : touched) count[key] = 0;
        touched.clear();
        if (candidates % 8192 == 0) std::cerr << "candidates processed=" << candidates << " survived=" << survived << std::endl;
    }
    require(candidates == 64512, "projection candidate count");
    std::cerr << "candidates=" << candidates << " survive=" << survived << " trace-one pairs tested=" << trials << std::endl;
}
