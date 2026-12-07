"""Write a normalized finite native packing instance from a cold W102 replay."""
import argparse
import collections
import csv
import json
from pathlib import Path
import struct


def neg(x):
    return sum((-(x // 3**i % 3) % 3) * 3**i for i in range(7))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('replay', type=Path)
    parser.add_argument('instance', type=Path)
    args = parser.parse_args()
    source = args.replay
    axes = [x for x in range(1, 2187) if x < neg(x)]
    geometry = list(struct.iter_unpack('<13H', (source / 'domain.u16').read_bytes()))
    options = collections.defaultdict(set)
    with (source / 'current-913-marks.tsv').open() as file:
        for row in csv.DictReader(file, delimiter='\t'):
            assert row['pivot'] == '913'
            if row['result'] in ('unknown', 'witness'):
                options[int(row['host']), int(row['quad'])].add(int(row['group']))
    groups = sorted(set.union(*options.values()))
    assert len(groups) == 37
    anchors = {913}
    for name in ('D112-signed.txt', 'D112-compulsory-host.txt'):
        for row in (source / name).read_text().splitlines():
            axis, value = map(int, row.split())
            if value == 0:
                anchors.add(axis)
    marks = sorted(options)
    ids = {m: i for i, m in enumerate(marks)}
    with args.instance.open('w') as out:
        print(*axes, file=out)
        print(len(anchors), *(axes.index(x) for x in sorted(anchors)), file=out)
        print(len(marks), file=out)
        for host, quad in marks:
            group_bits = sum(1 << groups.index(g) for g in options[host,quad])
            print(host, quad, group_bits, *geometry[host], file=out)
        for index in range(1, 7):
            for name in (f'singleton-base-{index}.json',f'walk-base-{index}.json'):
                case = json.loads((source / name).read_text())
                selected = sorted({ids[tuple(p)] for p in case['chosen_by_group'].values()})
                print(len(selected), *selected, file=out)


if __name__ == '__main__':
    main()
