"""Compare the Lean reader's operations with every original reference record."""

import argparse
import hashlib
import json
from pathlib import Path
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    original = args.original.resolve()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(original))
    from verify_memo import unpack

    stream = (original / "case14.per").read_bytes()
    expected = unpack(stream)
    chunks = [int.from_bytes(stream[start:start + 256], "little")
              for start in range(0, len(stream), 256)]

    def byte(position):
        index, offset = divmod(position, 256)
        word = chunks[index] if index < len(chunks) else 0
        return (word >> (8 * offset)) & 255

    def varint(fuel, position):
        if not fuel:
            raise ValueError("Reference varint exceeds its checked fuel")
        digit = byte(position)
        if digit < 128:
            return digit, position + 1
        rest, after = varint(fuel - 1, position + 1)
        return digit % 128 + 128 * rest, after

    def permutation(size, rank):
        available = list(range(2, size))
        scale = 1
        for factor in range(1, size - 1):
            scale *= factor
        packed = 32
        shift = 10
        for fuel in range(size - 2, 0, -1):
            divisor = scale // fuel
            chosen, rank = divmod(rank, divisor)
            packed += available.pop(chosen) << shift
            scale = divisor
            shift += 5
        assert not available and rank == 0
        return packed

    count, position = varint(10, 0)
    assert count == len(expected) == 10674 and position == 2
    current = 0
    matched = 0
    image_entries = 0
    first = None
    last = None
    for _ in range(count):
        delta, position = varint(10, position)
        current += delta
        distance, position = varint(10, position)
        size, position = varint(10, position)
        rank, position = varint(10, position)
        assert 2 <= size <= 21
        packed = permutation(size, rank)
        image = [(packed >> (5 * vertex)) & 31 for vertex in range(size)]
        assert expected[current] == (current - distance, image)
        record = dict(position=current, source=current - distance, size=size,
                      rank=rank, image=image, after_byte=position)
        if first is None:
            first = record
        last = record
        matched += 1
        image_entries += size
    assert position == len(stream)

    pivots = (original / "case14.bin").read_bytes()
    pivot_checks = 0
    for offset in range(128):
        for count in range(1, 22):
            width = 0 if count <= 1 else (count - 1).bit_length()
            place, shift = divmod(offset, 8)
            bits = pivots[place] + (pivots[place + 1] << 8)
            actual = (bits >> shift) & ((1 << width) - 1)
            expected_bits = sum(((pivots[(offset + bit) // 8] >> ((offset + bit) % 8)) & 1)
                                << bit for bit in range(width))
            assert actual == expected_bits
            pivot_checks += 1

    final_cursor = 462287 + ((position - 2) << 20) + (current << 40)
    assert final_cursor & 1048575 == 462287
    assert (final_cursor >> 20) & 1048575 == position - 2
    assert final_cursor >> 40 == current
    record = dict(
        reference_sha256=hashlib.sha256(stream).hexdigest(),
        pivot_sha256=hashlib.sha256(pivots).hexdigest(),
        decoder_source_sha256=hashlib.sha256((output / "PackedMemo.lean").read_bytes()).hexdigest(),
        verifier_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        original_unpack_sha256=hashlib.sha256((original / "verify_memo.py").read_bytes()).hexdigest(),
        matched_references=matched, matched_image_entries=image_entries,
        exact_reference_bytes=position, final_cursor=final_cursor,
        pivot_boundary_examples=pivot_checks, first_reference=first, last_reference=last,
        scope="Independent numerical comparison of every reference; Lean kernel replay remains required")
    (output / "packed-decoder.json").write_text(json.dumps(record, indent=2) + "\n")
    print(json.dumps(record), flush=True)


if __name__ == "__main__":
    main()
