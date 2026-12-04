#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <set>
#include <vector>

using Mask = std::uint32_t;

struct Cube4 {
    std::array<Mask, 16> stars{};
    std::vector<Mask> faces;
    std::vector<Mask> middle_pairs;
    std::vector<int> upper_edges;

    Cube4() {
        int edge_id[16][4]{};
        int edge_count = 0;
        for (int vertex = 0; vertex < 16; ++vertex) {
            for (int axis = 0; axis < 4; ++axis) {
                if ((vertex >> axis) & 1) continue;
                int neighbor = vertex ^ (1 << axis);
                edge_id[vertex][axis] = edge_id[neighbor][axis] = edge_count;
                stars[vertex] |= Mask{1} << edge_count;
                stars[neighbor] |= Mask{1} << edge_count;
                if (std::popcount(static_cast<unsigned>(vertex)) >= 2) {
                    upper_edges.push_back(edge_count);
                }
                ++edge_count;
            }
        }
        assert(edge_count == 32 && upper_edges.size() == 16);
        for (int i = 0; i < 4; ++i) {
            for (int j = i + 1; j < 4; ++j) {
                middle_pairs.push_back((Mask{1} << edge_id[1 << i][j]) |
                                       (Mask{1} << edge_id[1 << j][i]));
                for (int vertex = 0; vertex < 16; ++vertex) {
                    if (vertex & ((1 << i) | (1 << j))) continue;
                    faces.push_back((Mask{1} << edge_id[vertex][i]) |
                                    (Mask{1} << edge_id[vertex][j]) |
                                    (Mask{1} << edge_id[vertex ^ (1 << i)][j]) |
                                    (Mask{1} << edge_id[vertex ^ (1 << j)][i]));
                }
            }
        }
        assert(faces.size() == 24 && middle_pairs.size() == 6);
    }
};

struct Fiber {
    Mask edges;
    unsigned degree_two_vertices;
};

std::vector<Fiber> eligible_fibers(const Cube4& cube) {
    std::vector<Fiber> fibers;
    std::array<Mask, 65536> upper_masks{};
    for (unsigned subset = 1; subset < upper_masks.size(); ++subset) {
        unsigned first = std::countr_zero(subset);
        upper_masks[subset] = upper_masks[subset & (subset - 1)] |
                              (Mask{1} << cube.upper_edges[first]);
    }
    int largest = 0;
    // At rank zero the full star is forced. At each rank-two vertex
    // at most one lower edge survives, giving six independent ternary
    // choices. The remaining sixteen upper edges are arbitrary.
    for (int code = 0; code < 729; ++code) {
        int digits = code;
        Mask lower = cube.stars[0];
        for (Mask pair : cube.middle_pairs) {
            int digit = digits % 3;
            digits /= 3;
            Mask first = pair & -pair;
            if (digit == 1) lower |= first;
            if (digit == 2) lower |= pair ^ first;
        }
        for (Mask upper : upper_masks) {
            Mask edges = lower | upper;
            int size = std::popcount(edges);
            if (size < 21) continue;
            bool full_face = std::any_of(cube.faces.begin(), cube.faces.end(),
                                         [&](Mask face) { return (face & edges) == face; });
            if (full_face) continue;
            largest = std::max(largest, size);
            int min_degree = 4;
            unsigned degree_two = 0;
            for (unsigned v = 0; v < 16; ++v) {
                int degree = std::popcount(edges & cube.stars[v]);
                min_degree = std::min(min_degree, degree);
                if (degree == 2) degree_two |= 1u << v;
            }
            if (min_degree >= 2) fibers.push_back({edges, degree_two});
        }
    }
    assert(largest == 22);
    std::sort(fibers.begin(), fibers.end(), [](Fiber a, Fiber b) { return a.edges < b.edges; });
    assert(std::adjacent_find(fibers.begin(), fibers.end(),
                              [](Fiber a, Fiber b) { return a.edges == b.edges; }) == fibers.end());
    return fibers;
}

int main() {
    Cube4 cube;
    auto fibers = eligible_fibers(cube);
    int count21 = 0, count22 = 0;
    std::uint64_t hash = 14695981039346656037ull;
    for (Fiber f : fibers) {
        (std::popcount(f.edges) == 21 ? count21 : count22)++;
        // FNV-1a over sorted four-byte little-endian edge masks.
        for (int b = 0; b < 4; ++b) {
            hash ^= (f.edges >> (8 * b)) & 255u;
            hash *= 1099511628211ull;
        }
    }
    std::set<Mask> diagonal21, diagonal22;
    std::uint64_t pairs21 = 0, pairs22 = 0;
    for (Fiber a : fibers) {
        for (Fiber b : fibers) {
            if (std::popcount(b.edges) != 22 || (a.degree_two_vertices & b.degree_two_vertices)) continue;
            Mask common = a.edges & b.edges & ~cube.stars[0];
            if (std::popcount(a.edges) == 21) {
                diagonal21.insert(common);
                ++pairs21;
            } else {
                diagonal22.insert(common);
                ++pairs22;
            }
        }
    }
    auto minimum_common = [&](const std::set<Mask>& first) {
        int minimum = 32;
        for (Mask a : first) {
            for (Mask b : diagonal22) minimum = std::min(minimum, std::popcount(a & b));
        }
        return minimum;
    };
    int min21 = minimum_common(diagonal21);
    int min22 = minimum_common(diagonal22);
    assert(count21 == 5784 && count22 == 448);
    assert(pairs21 == 4008 && pairs22 == 1488);
    assert(diagonal21.size() == 952 && diagonal22.size() == 588);
    assert(min21 == 1 && min22 == 2);
    std::cout << "{\n  \"rooted_Q4_maximum_edges\": 22,\n"
              << "  \"eligible_21_edge_fibers\": " << count21 << ",\n"
              << "  \"eligible_22_edge_fibers\": " << count22 << ",\n"
              << "  \"sorted_eligible_masks_fnv1a64\": \"" << std::hex << hash << std::dec << "\",\n"
              << "  \"compatible_opposite_pairs_21_22\": " << pairs21 << ",\n"
              << "  \"compatible_opposite_pairs_22_22\": " << pairs22 << ",\n"
              << "  \"distinct_common_masks_21_22\": " << diagonal21.size() << ",\n"
              << "  \"distinct_common_masks_22_22\": " << diagonal22.size() << ",\n"
              << "  \"minimum_common_nonroot_edges_21_22_22_22\": " << min21 << ",\n"
              << "  \"minimum_common_nonroot_edges_22_22_22_22\": " << min22 << ",\n"
              << "  \"labeled_quadruples_covered\": " << (pairs21 + pairs22) * pairs22 << ",\n"
              << "  \"exit_status\": 0\n}\n";
}
