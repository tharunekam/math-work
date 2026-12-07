"""Run the original square solver on fixed order-11 or order-12 N=67 ordinary boards."""
import argparse
from collections import defaultdict
from hashlib import sha1
from pathlib import Path
import json
import subprocess
import tempfile

SOURCE = "970156b34bc926a6c931ff93792afbefb783824d"
HERE = Path(__file__).resolve().parent
CONTROL = (36, 9, 0x203CF)
CASES = {(66,11):5189, (66,12):3769, (72,11):10182, (72,12):7551,
         (76,11):18503, (76,12):16018, (112,11):3851, (112,12):16703}

MAIN = r"""
int main() {
    int side, order;
    unsigned long long mask, budget;
    while (std::cin >> side >> order >> mask >> budget) {
        Solver solver{};
        solver.side = side;
        solver.n = order;
        solver.rotate = true;
        solver.limit = budget;
        vector<int> labels;
        int area = 0, stripe = 0;
        std::bitset<1024> reachable(1);
        for (Mask m = mask; m != 0; m &= m-1) {
            const int k = std::countr_zero(m) + 1;
            if (k == 17 || k > 33 || 2*k > side) return 2;
            area += 2*k*k;
            labels.push_back(k);
            solver.width.push_back(k);
            solver.height.push_back(2*k);
            if (k & 1) { reachable |= reachable << k; stripe += k; }
        }
        if (area != side*side || static_cast<int>(labels.size()) != order) return 3;
        if (stripe % 2 != 0 || !reachable[stripe/2]) {
            std::cout << mask << " stripe 0\n";
            continue;
        }
        const bool found = solver.run();
        const char *status = found ? "square" : solver.reached_limit ? "partial" : "exhausted";
        std::cout << mask << " " << status << " " << solver.visits;
        if (found) {
            for (int i = 0; i < order; i++) {
                std::cout << " " << labels[i] << "," << solver.x[i] << "," << solver.y[i]
                          << "," << solver.width[i] << "," << solver.height[i];
            }
        }
        std::cout << "\n";
    }
    return std::cin.eof() ? 0 : 4;
}
"""

def subsets(scales):
    rows = [(0, 0, 0)]
    for k in scales:
        rows += [(a+k*k, n+1, m | (1 << (k-1))) for a,n,m in rows]
    return rows

def candidates(side, order):
    ks = [k for k in range(1,34) if k != 17 and 2*k <= side]
    cut = len(ks)//2
    right = defaultdict(list)
    for a,n,m in subsets(ks[cut:]):
        right[(a,n)].append(m)
    target = side*side//2
    for a,n,m in subsets(ks[:cut]):
        for other in right.get((target-a, order-n), ()):
            yield m | other

def validate_square(mask, side, placements):
    seen = set()
    cells = bytearray(side*side)
    for row in placements:
        k,x,y,w,h = map(int, row.split(","))
        assert k not in seen and mask & (1 << (k-1))
        seen.add(k)
        assert sorted((w,h)) == [k,2*k] and x>=0 and y>=0 and x+w<=side and y+h<=side
        for yy in range(y,y+h):
            start = yy*side+x
            assert not any(cells[start:start+w])
            cells[start:start+w] = bytes([1])*w
    assert len(seen) == mask.bit_count() and all(cells)

def run_case(exe, side, order, masks, budget, directory, label):
    requests = "".join(f"{side} {order} {mask} {budget}\n" for mask in masks)
    run = subprocess.run([str(exe)], input=requests, text=True, capture_output=True, check=True)
    (directory / f"{label}.stdout").write_text(run.stdout)
    lines = run.stdout.splitlines()
    assert len(lines) == len(masks)
    result = {"side":side, "order":order, "budget":budget, "tested":len(lines),
              "stripe":0, "exhausted":0, "visits":0, "partials":[], "squares":[]}
    for mask, line in zip(masks, lines):
        number, status, visits, *placements = line.split()
        assert int(number) == mask
        result["visits"] += int(visits)
        if status == "square":
            validate_square(mask,side,placements)
            result["squares"].append({"mask":hex(mask),"placements":placements})
        elif status == "partial":
            result["partials"].append(hex(mask))
        else:
            assert status in ("stripe","exhausted")
            result[status] += 1
    (directory / f"{label}.json").write_text(json.dumps(result,indent=2) + "\n")
    return result

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("side",type=int)
    parser.add_argument("order",type=int)
    parser.add_argument("out",type=Path)
    parser.add_argument("--budget",type=int,default=5000000)
    parser.add_argument("--first",type=int,default=0)
    parser.add_argument("--limit",type=int,default=None)
    args = parser.parse_args()
    pair = (args.side,args.order)
    assert pair in CASES and args.budget>0 and args.first>=0 and (args.limit is None or args.limit>0)
    args.out.mkdir(parents=True,exist_ok=True)
    source = subprocess.check_output(["git","-C",str(HERE),"cat-file","blob",SOURCE])
    assert sha1(f"blob {len(source)}\0".encode()+source).hexdigest() == SOURCE
    prefix,marker,_ = source.decode().partition("\n#include <cmath>\nstruct Dominoes")
    assert marker and "struct Solver {" in prefix
    masks = list(candidates(*pair))
    assert len(masks) == len(set(masks)) == CASES[pair]
    stop = len(masks) if args.limit is None else min(len(masks),args.first+args.limit)
    assert args.first<stop
    with tempfile.TemporaryDirectory() as td:
        cpp = Path(td)/"solve.cpp"
        exe = Path(td)/"solve"
        cpp.write_text(prefix + "\n" + MAIN)
        subprocess.run(["g++","-O3","-std=c++20",str(cpp),"-o",str(exe)],check=True)
        version = subprocess.check_output(["g++","--version"],text=True)
        (args.out/"compiler-version.txt").write_text(version)
        s,n,m = CONTROL
        control = run_case(exe,s,n,[m],5000000,args.out,"control")
        assert len(control["squares"])==1 and not control["partials"]
        label = f"side-{args.side}-order-{args.order}-{args.first}-{stop-1}"
        result = run_case(exe,*pair,masks[args.first:stop],args.budget,args.out,label)
        print(label, result["tested"], result["visits"], len(result["partials"]), len(result["squares"]))

if __name__ == "__main__":
    main()
