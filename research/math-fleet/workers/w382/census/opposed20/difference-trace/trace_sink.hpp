#pragma once
#include <array>
#include <cstdint>
#include <fstream>

class TraceSink {
    std::ofstream out;
public:
    TraceSink() {
        out.exceptions(std::ios::badbit | std::ios::failbit);
        out.open("join-order.bin", std::ios::binary | std::ios::trunc);
    }

    void pair(std::uint64_t left, std::uint64_t rightInward) {
        std::array<char, 16> record{};
        for (unsigned i = 0; i < 8; ++i) {
            record[i] = static_cast<char>((left >> (8*i)) & 255);
            record[8+i] = static_cast<char>((rightInward >> (8*i)) & 255);
        }
        out.write(record.data(), record.size());
    }

    void finish() { out.close(); }
};
