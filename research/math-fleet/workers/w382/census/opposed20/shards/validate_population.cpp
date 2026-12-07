#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>

int main(int argc, char** argv) {
    if (argc != 17) throw std::runtime_error("Expected eight chunk paths and preceding words");
    std::uint64_t previous = 0;
    std::uint64_t rows = 0;
    for (int chunk = 1; chunk < argc; chunk += 2) {
        if (std::stoull(argv[chunk + 1]) != previous)
            throw std::runtime_error("Chunk boundary does not continue the preceding word");
        std::ifstream input(argv[chunk], std::ios::binary);
        if (!input) throw std::runtime_error("Missing population chunk");
        std::uint64_t delta = 0;
        unsigned shift = 0;
        char character;
        while (input.get(character)) {
            unsigned byte = static_cast<unsigned char>(character);
            if (shift > 42) throw std::runtime_error("Difference exceeds the45-bit domain");
            delta |= std::uint64_t(byte & 127) << shift;
            if (byte & 128) {
                shift += 7;
                continue;
            }
            if (!delta || delta >= (std::uint64_t(1) << 45) - previous)
                throw std::runtime_error("Decoded word is outside the strictly increasing45-bit domain");
            previous += delta;
            delta = 0;
            shift = 0;
            if (std::popcount(previous) != 21)
                throw std::runtime_error("Wrong half population");
            for (unsigned step = 1; 3 * step < 45; ++step) {
                if (previous & (previous >> step) & (previous >> (2 * step)) &
                    (previous >> (3 * step)))
                    throw std::runtime_error("A census word contains a four-term progression");
            }
            std::array<char, 8> bytes{};
            for (unsigned index = 0; index < 8; ++index)
                bytes[index] = static_cast<char>((previous >> (8 * index)) & 255);
            std::cout.write(bytes.data(), bytes.size());
            ++rows;
        }
        if (!input.eof() || shift || delta)
            throw std::runtime_error("Truncated population chunk");
    }
    if (rows != 8281508) throw std::runtime_error("Wrong complete census size");
    std::cerr << rows << ' ' << previous << '\n';
    return std::cout ? 0 : 1;
}
