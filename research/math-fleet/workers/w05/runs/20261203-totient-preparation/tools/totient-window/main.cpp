#include "totient.hpp"

#include <charconv>
#include <iostream>
#include <string_view>
#include <system_error>

using totient::U64;
using totient::U128;

namespace {

constexpr std::string_view usage =
    "totient-window phi FIRST LAST [--method segmented|dense] [--segment-size N]\n"
    "totient-window scan FIRST LAST --denominators D0,D1,... [--min-run K]\n"
    "                    [--emit-values] [--method segmented|dense] [--segment-size N]\n";

U64 number(std::string_view token, std::string_view name) {
    U64 out = 0;
    auto parse = std::from_chars(token.data(), token.data() + token.size(), out);
    if (token.empty() || parse.ec != std::errc{} || parse.ptr != token.data() + token.size()) {
        throw std::invalid_argument(std::string(name) + " must be an unsigned 64-bit integer");
    }
    return out;
}

std::vector<U64> period(std::string_view text) {
    std::vector<U64> result;
    for (;;) {
        const auto comma = text.find(',');
        const U64 value = number(text.substr(0, comma), "denominator");
        if (value == 0) {
            throw std::invalid_argument("denominators must be positive");
        }
        result.push_back(value);
        if (comma == std::string_view::npos) {
            return result;
        }
        text.remove_prefix(comma + 1);
    }
}

struct Options {
    bool scan;
    U64 first;
    U64 last;
    bool use_dense = false;
    U64 segment_size = 262144;
    std::vector<U64> denominators;
    U64 min_run = 2;
    bool emit_values = false;
};

Options parse_options(int argc, char** argv) {
    if (argc < 4) {
        throw std::invalid_argument("expected a mode and two inclusive endpoints");
    }
    const std::string_view mode = argv[1];
    if (mode != "scan" && mode != "phi") {
        throw std::invalid_argument("mode must be phi or scan");
    }
    Options options{};
    options.scan = mode == "scan";
    options.first = number(argv[2], "FIRST");
    options.last = number(argv[3], "LAST");
    if (options.first > options.last) {
        throw std::invalid_argument("FIRST exceeds LAST");
    }
    bool has_segment_size = false;
    for (int i = 4; i < argc; ++i) {
        const std::string_view name = argv[i];
        if (name == "--emit-values" && options.scan) {
            options.emit_values = true;
            continue;
        }
        if (i + 1 >= argc) {
            throw std::invalid_argument(std::string(name) + " requires an argument");
        }
        const std::string_view value = argv[++i];
        if (name == "--method" && (value == "segmented" || value == "dense")) {
            options.use_dense = value == "dense";
        } else if (name == "--segment-size") {
            has_segment_size = true;
            options.segment_size = number(value, "segment size");
            if (options.segment_size == 0 || options.segment_size > totient::max32) {
                throw std::invalid_argument("segment size must be between 1 and 2^32 - 1");
            }
        } else if (name == "--denominators" && options.scan) {
            options.denominators = period(value);
        } else if (name == "--min-run" && options.scan) {
            options.min_run = number(value, "minimum run length");
            if (options.min_run == 0) {
                throw std::invalid_argument("minimum run length must be positive");
            }
        } else {
            throw std::invalid_argument("unknown option or value: " + std::string(name));
        }
    }
    if (options.use_dense && has_segment_size) {
        throw std::invalid_argument("--segment-size applies only to the segmented sieve");
    }
    if (options.scan && options.denominators.empty()) {
        throw std::invalid_argument("scan requires --denominators");
    }
    if (options.scan && options.last > std::numeric_limits<U64>::max() - 2) {
        throw std::invalid_argument("LAST + 2 exceeds unsigned 64-bit range");
    }
    return options;
}

template <class Emit>
void stream(const Options& options, U64 last_index, Emit emit) {
    if (options.use_dense) {
        totient::dense(options.first, last_index, emit);
    } else if (last_index <= totient::max32) {
        totient::segmented<std::uint32_t>(options.first, last_index, options.segment_size, emit);
    } else {
        totient::segmented<U64>(options.first, last_index, options.segment_size, emit);
    }
}

void scan(const Options& options) {
    U64 left = 0, middle = 0;
    U64 run_first = 0, run_length = 0, run_count = 0;
    U128 run_value = 0;
    std::size_t phase = options.first % options.denominators.size();
    auto end_run = [&] {
        if (run_length >= options.min_run) {
            ++run_count;
            std::cout << "run\t" << run_first << '\t' << run_length << '\t'
                      << totient::decimal(run_value) << '\n';
        }
    };
    stream(options, options.last + 2, [&](U64 index, U64 right) {
        if (index - options.first >= 2) {
            const U64 n = index - 2;
            U128 value;
            try {
                value = totient::exact_product(left, middle, right, options.denominators[phase]);
            } catch (const std::exception& error) {
                throw std::runtime_error("at start " + std::to_string(n) + ": " + error.what());
            }
            if (++phase == options.denominators.size()) {
                phase = 0;
            }
            if (options.emit_values) {
                std::cout << "value\t" << n << '\t' << totient::decimal(value) << '\n';
            }
            if (run_length == 0 || value != run_value) {
                end_run();
                run_first = n;
                run_value = value;
                run_length = 1;
            } else {
                ++run_length;
            }
        }
        left = middle;
        middle = right;
    });
    end_run();
    std::cout.flush();
    if (!std::cout) {
        throw std::runtime_error("output write failed");
    }
    std::cerr << "complete\tfirst=" << options.first << "\tlast=" << options.last
              << "\tvalues=" << options.last - options.first + 1 << "\truns=" << run_count << '\n';
}

} // namespace

int main(int argc, char** argv) {
    static_assert(sizeof(std::size_t) >= sizeof(U64), "a 64-bit host is required");
    std::ios::sync_with_stdio(false);
    if (argc == 2 && std::string_view(argv[1]) == "--help") {
        std::cout << usage;
        return 0;
    }
    try {
        const auto options = parse_options(argc, argv);
        if (options.scan) {
            scan(options);
        } else {
            stream(options, options.last, [](U64 n, U64 phi) {
                std::cout << n << '\t' << phi << '\n';
            });
        }
        std::cout.flush();
        if (!std::cout) {
            throw std::runtime_error("output write failed");
        }
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "error: " << error.what() << '\n';
        return 1;
    }
}
