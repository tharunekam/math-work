"""Verify every numerical affine-dual leaf independently with integer arithmetic."""
import argparse
import json
from collections import Counter
from pathlib import Path
from bench import prepare


def replay(tree, length, bound, bank):
    rows = prepare(length, bank)
    stats = Counter()

    def visit(node, selected, omitted):
        kind = node[0]
        if kind == "s":
            _, point, on, off = node
            assert isinstance(point, int) and 0 <= point < length
            assert point not in selected and point not in omitted
            stats["splits"] += 1
            visit(on, selected | {point}, omitted)
            visit(off, selected, omitted | {point})
            return

        if kind == "c":
            denominator, prices = 0, [(node[1], 1)]
        elif kind == "p":
            denominator, prices = 1, [(index, 1) for index in node[1:]]
        elif kind == "l":
            _, denominator, prices = node
        else:
            raise ValueError(f"Unexpected leaf {kind}")
        assert isinstance(denominator, int) and denominator >= 0
        coefficients = [0] * length
        cost = 0
        for row_index, price in prices:
            assert isinstance(row_index, int) and 0 <= row_index < len(rows)
            assert isinstance(price, int) and price > 0
            _, width, holes, start, step = rows[row_index]
            assert width > 0 and step > 0 and 0 <= start and start+(width-1)*step < length
            cost += price * (width-holes)
            for position in range(start, start+width*step, step):
                coefficients[position] += price
        slack = sum(max(0,denominator-c) for i,c in enumerate(coefficients) if i not in omitted)
        bonus = sum(max(0,coefficients[i]-denominator) for i in selected)
        assert cost+slack < (bound+1)*denominator+bonus
        stats["leaves"] += 1
        stats["priced_rows"] += len(prices)
    visit(tree,set(),set())
    return dict(stats)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("length", type=int)
    parser.add_argument("bound", type=int)
    parser.add_argument("bank", choices=["verified","verified32","prior","literature"])
    parser.add_argument("file", type=Path)
    args = parser.parse_args()
    content = json.loads(args.file.read_text())
    tree = content["tree"] if isinstance(content, dict) else content
    print(json.dumps(replay(tree,args.length,args.bound,args.bank)))
