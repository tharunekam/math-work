"""Compile the optional three-row pruning stage over the audited pair-search baseline."""
import argparse
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("binary", type=Path)
parser.add_argument("--max-rows", type=int, default=6)
args = parser.parse_args()
if not 3 <= args.max_rows <= 12:
    raise ValueError("choose three to twelve narrow rows")
here = Path(__file__).resolve().parent
base = (here.parent/"upstream"/"search.cpp").read_text().split("struct MeasuredRow",1)[0]
rule = (here/"pair_neighborhood.cpp").read_text()
def replace_once(old, new):
    global rule
    if rule.count(old) != 1:
        raise ValueError("pair baseline changed at "+old[:42])
    rule = rule.replace(old, new)
replace_once("Word splits=0, leaves=0,", "Word tuples=0, product_forces=0, product_conflicts=0;\n    Word splits=0, leaves=0,")
replace_once("void search(State state", (here/"row_products.hpp").read_text()+"\nvoid search(State state")
replace_once("        const auto removed=population(blue);", """
        auto ordered=small;
        std::stable_sort(ordered.begin(), ordered.end(), [](const auto& left, const auto& right) {
            return left.first < right.first;
        });
        const auto n=std::min(ordered.size(), std::size_t(MAX_PRODUCT_ROWS));
        for (std::size_t i=0; i<n; ++i)
            for (std::size_t j=i+1; j<n; ++j)
                for (std::size_t k=j+1; k<n; ++k)
                    if (!infer_three_rows(ordered[i].second, ordered[j].second, ordered[k].second,
                                          free, graph, blue, count)) {
                        ++count.leaves;
                        return;
                    }
        const auto removed=population(blue);""")
replace_once("<<stats.blue_forces<<' '<<stats.edges<<std::endl", "<<stats.blue_forces<<' '<<stats.edges<<' '<<stats.product_forces<<' '<<stats.product_conflicts<<' '<<stats.tuples<<std::endl")
with tempfile.TemporaryDirectory() as temp:
    source=Path(temp)/"three-rows.cpp"
    source.write_text("#include <algorithm>\n#define MAX_PRODUCT_ROWS "+str(args.max_rows)+"\n"+base+"\n"+rule)
    subprocess.run(["g++","-std=c++20","-O1","--param","ggc-min-expand=5","--param","ggc-min-heapsize=8192",
                    "-fno-var-tracking","-march=x86-64-v3",str(source),"-o",str(args.binary)],check=True)
