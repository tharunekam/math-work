"""Stream exact terminal-factor joins with a single bounded-residue prefix index."""
from argparse import ArgumentParser
from collections import defaultdict
from math import prod
from pathlib import Path
import json
import hashlib

from meet_factors import PRIMES
from smooth_frontier import exponent_bounds


def configurations(block, other, required, bounds, q, exponent,
                   leading=False, head_gain=(1, 1)):
    choices = []
    for prime in block:
        rows = [] if prime in required else [(1, 0, 0)]
        for power in range(1, bounds[prime] + 1):
            code = str(prime) + str(power)
            rows.append((prime**power, int(code), len(code)))
        choices.append(rows)
    terminal = str(q) + str(exponent)
    remaining = []
    for position in range(len(block) + 1):
        free = block[position:] + other
        remaining.append((q**exponent * prod(free),
                          10**(len(terminal) + sum(len(str(p)) + 1 for p in free))))
    gain_numerator, gain_denominator = head_gain

    def walk(position, number, code, digits, place):
        product_bound, width_bound = remaining[position]
        prefix_width = code + 1 if leading else place
        if (number * product_bound * gain_denominator >=
                prefix_width * width_bound * gain_numerator):
            return
        if position == len(block):
            yield number, code, digits
            return
        for factor, next_code, width in choices[position]:
            multiplier = 10**width
            yield from walk(position + 1, number * factor,
                            code * multiplier + next_code, digits + width,
                            place * multiplier)

    yield from walk(0, 1, 0, 0, 1)


def run(q, checkpoint=None):
    assert q in PRIMES
    lower = [p for p in PRIMES if p < q]
    maximum = exponent_bounds(lower + [q])[-1]
    rows = []
    skipped = []
    hits = []
    source_hash = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    if checkpoint is not None and checkpoint.exists():
        old = json.loads(checkpoint.read_text())
        if old.get('source_sha256') == source_hash and old['largest_prime'] == q:
            rows = old['rows']
            skipped = old['excluded_by_forced_support_bound']
            hits = old['fixed_points']
    completed = {row['e'] for row in rows}
    excluded = {row[0] for row in skipped}

    def result(complete):
        return dict(largest_prime=q, unconditional_exponent_cap=maximum,
                    excluded_by_forced_support_bound=skipped, rows=rows,
                    fixed_points=hits, complete=complete, source_sha256=source_hash)

    def save(complete):
        if checkpoint is not None:
            temporary = checkpoint.with_suffix('.partial')
            temporary.write_text(json.dumps(result(complete), indent=2) + '\n')
            temporary.replace(checkpoint)

    modulus = 10**8
    for exponent in range(1, maximum + 1):
        if exponent in completed or exponent in excluded:
            continue
        required = {p for p in (2, 5) if exponent % p == 0}
        support = [p for p in lower if p not in (2, 5) or p in required]
        bounds = dict(zip(support + [q], exponent_bounds(support + [q])))
        if exponent > bounds[q]:
            skipped.append([exponent, bounds[q]])
            continue
        split = max(3, min(5, (len(support) - 1) // 2))
        left, right = support[:split], support[split:]
        assert all(p > 5 for p in right)
        prefixes = defaultdict(list)
        top_numerator, top_denominator = 0, 1
        prefix_count = 0
        for number, code, _ in configurations(left, right, required, bounds,
                                              q, exponent, leading=True):
            prefixes[number % modulus].append((number, code))
            prefix_count += 1
            if (code + 1) * top_denominator > top_numerator * number:
                top_numerator, top_denominator = code + 1, number
        suffix_count = 0
        residue_count = 0
        matches = []
        terminal = str(q) + str(exponent)
        terminal_place = 10**len(terminal)
        terminal_power = q**exponent
        top = top_numerator, top_denominator
        for number, code, width in configurations(right, [], required, bounds,
                                                  q, exponent, head_gain=top):
            suffix_count += 1
            number *= terminal_power
            code = code * terminal_place + int(terminal)
            width += len(terminal)
            full_modulus = 10**width
            bucket_modulus = min(full_modulus, modulus)
            residue = code * pow(number, -1, bucket_modulus) % bucket_modulus
            for key in range(residue, modulus, bucket_modulus):
                for prefix_number, prefix_code in prefixes.get(key, ()):
                    combined = prefix_number * number
                    if (combined - code) % full_modulus:
                        continue
                    residue_count += 1
                    if combined == prefix_code * full_modulus + code:
                        matches.append([prefix_number, prefix_code, number, code])
        row = dict(e=exponent, forced_prefix_primes=sorted(required),
                   optional_support=support, prefixes=prefix_count,
                   suffixes=suffix_count, whole_residues=residue_count, hits=matches)
        rows.append(row)
        hits.extend(matches)
        save(False)
        print(q, exponent, prefix_count, suffix_count, residue_count,
              len(matches), flush=True)
    save(True)
    return result(True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('prime', type=int)
    parser.add_argument('output')
    args = parser.parse_args()
    run(args.prime, Path(args.output))
