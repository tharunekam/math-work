#!/usr/bin/env python3
"""Recompute the 7001! membership witness from the exact packed Lean source files."""
from argparse import ArgumentParser
from hashlib import sha256
from json import dumps
from math import factorial, isqrt, prod
from pathlib import Path
import re

def prime_pages(source):
    body = source.split("def primeLookupWord (", 1)[1].split(":=", 1)[1].split("def goals", 1)[0]
    tokens = iter(re.findall(r"0x[0-9a-fA-F]+|[a-zA-Z]+|[0-9]+|[=<]", body))
    def parse():
        first = next(tokens)
        if first.startswith("0x"):
            return int(first, 16)
        assert (first, next(tokens)) == ("if", "j")
        op, bound, then = next(tokens), int(next(tokens)), next(tokens)
        assert op in ("=", "<") and then == "then"
        yes = parse()
        assert next(tokens) == "else"
        return (op, bound, yes, parse())
    tree = parse()
    assert next(tokens, None) is None
    def lookup(j):
        node = tree
        while isinstance(node, tuple):
            op, bound, yes, no = node
            condition = j == bound if op == "=" else j < bound
            node = yes if condition else no
        return node
    return [lookup(i) for i in range(57)]

def legendre(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total

def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source_dir", type=Path, help="directory containing FactorialTable.lean and SearchData.lean")
    directory = parser.parse_args().source_dir
    sources = {name: (directory/name).read_bytes() for name in ["FactorialTable.lean","SearchData.lean"]}
    exponents = re.search(r"def factorialExponent\b.*?\(0x([0-9a-fA-F]+)\s*>>>\s*\(13\*i\)\)\s*%\s*8192", sources["FactorialTable.lean"].decode(), re.S)
    assert exponents is not None
    packed = int(exponents.group(1), 16)
    words = prime_pages(sources["SearchData.lean"].decode())
    fields = [(words[i//16] >> (13*(i%16))) & 8191 for i in range(901)]
    sieve = bytearray([1])*7002
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(7001)+1):
        if sieve[p]:
            sieve[p*p:7002:p] = bytes((7001-p*p)//p+1)
    assert fields == [p for p, yes in enumerate(sieve) if yes]
    assert packed >> (13*901) == 0
    valuations = [legendre(7001,p) for p in fields]
    assert valuations == [(packed >> (13*i)) & 8191 for i in range(901)]
    value = prod(p**e for p,e in zip(fields,valuations))
    assert value == factorial(7001)
    print(dumps({"prime_count":len(fields),"max_exponent":max(valuations),"factorial_bits":value.bit_length(),
                 "factorial_hex_sha256":sha256(format(value,"x").encode()).hexdigest(),
                 "source_sha256":{name:sha256(src).hexdigest() for name,src in sources.items()}}, indent=2))

if __name__ == "__main__":
    main()
