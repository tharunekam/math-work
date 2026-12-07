"""Restrict the original root enumeration to strictly increasing verified row ordinals."""
from pathlib import Path
import sys


def generate(src):
    def once(old, new):
        nonlocal src
        if src.count(old) != 1:
            raise ValueError("unrecognized event solver: " + old)
        src = src.replace(old, new)
    src = "#include <fstream>\n#include <cstdlib>\n#include <stdexcept>\n" + src
    once("    size_t first_ordinal = 0;", """    size_t first_ordinal = 0;
    vector<size_t> allowed_rows;
    size_t next_allowed = 0;
    bool filter_rows = false;""")
    once("            available_first_rows=root_count[0][side];", """            available_first_rows=root_count[0][side];
            if (const char *path = std::getenv("ORIENTED_ROW_ORDINALS")) {
                if (shard || shard_count != 1 || first_ordinal)
                    throw std::runtime_error("ordinal file conflicts with sharding");
                std::ifstream input(path);
                if (!input.is_open()) throw std::runtime_error("ordinal file is unreadable");
                filter_rows = true;
                size_t rank;
                while (input >> rank) {
                    if (rank >= available_first_rows ||
                        (!allowed_rows.empty() && rank <= allowed_rows.back()))
                        throw std::runtime_error("invalid or repeated ordinal");
                    allowed_rows.push_back(rank);
                }
                if (input.bad() || !input.eof()) throw std::runtime_error("malformed ordinal file");
            }""")
    once("                    const size_t rank=ordinal++;", """                    const size_t rank=ordinal++;
                    if (filter_rows) {
                        if (next_allowed == allowed_rows.size() || rank != allowed_rows[next_allowed])
                            return false;
                        ++next_allowed;
                    }""")
    once("                        const size_t stride=static_cast<size_t>(shard_count);", """                        if (filter_rows && (next_allowed == allowed_rows.size() ||
                            allowed_rows[next_allowed] >= ordinal + count)) {
                            ordinal += count;
                            continue;
                        }
                        const size_t stride=static_cast<size_t>(shard_count);""")
    once("            if(visit(visit,0,side,0,0))return true;", """            if(visit(visit,0,side,0,0))return true;
            if (filter_rows && !reached_limit && next_allowed != allowed_rows.size())
                throw std::runtime_error("did not visit every requested ordinal");""")
    return src


if __name__ == "__main__":
    Path(sys.argv[2]).write_text(generate(Path(sys.argv[1]).read_text()))
