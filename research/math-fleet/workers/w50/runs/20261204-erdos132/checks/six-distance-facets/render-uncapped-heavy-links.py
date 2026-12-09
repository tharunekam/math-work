"""Emit the precise physical signed-six-point witness behind each selected cylinder."""
import json
import sys
from pathlib import Path


def pack(word):
    return sum(int(tag) << (3 * i) for i, tag in enumerate(word))


def lines(path):
    return path.read_text(encoding="utf-8").splitlines()


def gram(path):
    return [line.split(":")[0] for line in lines(path) if line and not line.startswith("#")]


def providers(packet):
    # These are the identical signed source indices used by make-seven-direct-stars.py.
    words = lines(packet / "seven-star-direct/sources.txt")
    previous = lines(packet / "six-pin-pair-direct/sources.txt")
    assert len(words) == 11324 and words[:len(previous)] == previous
    upper = gram(packet / "anchored-five-hue.gram")
    lower = gram(packet / "four-hue-seven.gram")
    direct = list(dict.fromkeys(lines(packet / "six-pin-single-target-words.txt")
                                + lines(packet / "six-pin-pair-target-words.txt")))
    mass = [14] * 510
    for row in lines(packet / "anchored-inclusions.pack"):
        if row and not row.startswith("#"):
            mass[int(row.split()[3])] += 1
    pages, weights = [[] for _ in range(48)], [0] * 48
    for index in sorted(range(510), key=lambda n: -mass[n]):
        lead = min(range(48), key=weights.__getitem__)
        pages[lead].append(index)
        weights[lead] += mass[index]
    which = {}
    for page, indices in enumerate(pages):
        for index in indices:
            which[upper[index]] = f"Upper{page:03}"
    for index, word in enumerate(lower):
        which[word] = f"Lower{index // 32:03}"
    for index, word in enumerate(direct):
        which[word] = f"Direct{index // 24:03}"
    stems = ["SixPinDenied" if i < len(previous) else "SevenExtraDeny" for i in range(len(words))]
    return words, [prefix + which[word] for prefix, word in zip(stems, words)]


def main(packet, compressed, destination):
    packet, destination = Path(packet), Path(destination)
    words, original = providers(packet)
    basis = json.loads((packet / "seven-anchor-word-banks.json").read_text())["seven"]
    roots = json.loads(Path(compressed).read_text())
    arity = {n * (n-1) // 2: n for n in range(4, 9)}
    schedule = []
    for index, root in enumerate(roots):
        base = pack(basis[index]["word"])
        stem, scope = f"UncappedHeavyR{index:02}", f"Erdos132.UncappedHeavyCover.R{index}"
        entries = root["patterns"]
        def emit(name, imports, body):
            data = ["import " + imp for imp in dict.fromkeys(imports)]
            data.extend(["set_option maxHeartbeats 0", "set_option maxRecDepth 100000",
                         "namespace " + scope, "open Erdos132.UncappedHeavyCover", *body,
                         "end " + scope, ""])
            (destination / (name + ".lean")).write_text("\n".join(data), encoding="utf-8", newline="\n")
            schedule.append(name)
        parts = []
        for start in range(0, len(entries), 16):
            name = f"{stem}Signed{start:03}"
            parts.append(name)
            imports, body = [stem + "Book", "UncappedHeavyGeometry"], []
            for j, (mask, partial, serial, sites, hues) in enumerate(entries[start:start+16], start):
                word = words[serial]
                n, k = arity[len(word)], 1 + max(map(int, word))
                pad = 0
                for i in range(7):
                    if mask & (1 << i):
                        pad += (partial % 5) * 5**i
                        partial //= 5
                assert partial == 0
                imports.append(original[serial])
                record = f"⟨{mask},{pad},{n},{k},{pack(word)},{sites},{hues}⟩"
                body.append(f"theorem linked{j} : Linked {base} ⟨{mask},{pad}⟩ :=\n"
                            f"  ⟨{record},rfl,rfl,by decide,by decide,Erdos132.SixPinExcluded.deny{serial}⟩")
            emit(name, imports, body)
        trees = []
        def links(lo, hi):
            if lo >= hi:
                return "True.intro"
            mid = (lo + hi) // 2
            left, right = links(lo, mid), links(mid + 1, hi)
            term = f"⟨linked{mid},{left},{right}⟩"
            if hi - lo >= 8:
                trees.append(f"theorem links{mid} : book{mid}.Links {base} := {term}")
                return f"links{mid}"
            return term
        total = links(0, len(entries))
        trees += [f"theorem allLinked : bank.Links {base} := {total}",
                  f"theorem source (i : Nat) (c : Cylinder) (hit : bank.lookup i=some c) "
                  f": Linked {base} c := Book.Links.member bank allLinked hit",
                  "#print axioms source"]
        emit(stem + "Links", parts or [stem + "Book", "UncappedHeavyGeometry"], trees)
    (destination / "UncappedHeavyLinksSchedule.txt").write_text("\n".join(schedule) + "\n", encoding="utf-8")
    return len(schedule)


if __name__ == "__main__":
    print(main(*sys.argv[1:]))
