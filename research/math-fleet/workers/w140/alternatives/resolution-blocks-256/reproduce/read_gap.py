"""Independently decode every emitted parent ID, including short and long prefix cases."""
import os
from pathlib import Path
import re
import runpy

alternatives = Path(__file__).resolve().parents[2]
exact = Path(os.environ.get("W140_EXACT_TOOLS", alternatives / "pure-resolution" / "reproduce"))
blocks = Path(os.environ.get("W140_BLOCK_TOOLS", alternatives / "resolution-blocks" / "reproduce"))
rice = runpy.run_path(str(exact / "validate.py"))
prefix = runpy.run_path(str(blocks / "validate.py"))


def gap_reader(source):
    first = prefix["accessor"](source, "gapPrimary")
    books = [int(re.search(r"^def gap"+name+r" : Nat := (\S+)$", source, re.M)[1], 0)
             for name in ("Far", "Near")]
    for ctx, book in enumerate(books):
        for seq in range(128):
            v = first(ctx * 128 + seq)
            if v != 0:
                val, rest = rice["digit"](book, seq | (0xaca5 << 7))
                if (v // 16, (seq | (0xaca5 << 7)) >> (v % 16)) != (val, rest):
                    raise ValueError("short magnitude prefix disagrees with full tree")
    def read(word, ctx):
        entry = first(ctx * 128 + word % 128)
        if entry:
            sym, remaining = entry // 16, word >> (entry % 16)
        else:
            sym, remaining = rice["digit"](books[ctx], word)
        level, leading = divmod(sym, 4)
        bits = max(0, level - 2)
        span = (1 << level) + (leading << bits) + (remaining % (1 << bits))
        return span, remaining >> bits
    return read


def decode(source):
    text = source.read_text()
    ids = rice["numerical_pages"](text, "setUnions")
    masks = rice["numerical_pages"](text, "memberships")
    g = int(re.search(r"let g := i / (\d+)", text)[1])
    base = int(re.search(r"if j < (\d+) then \[\] else", text)[1])
    pattern = rf"readUnion \({base} \+ {g}\*g - (\d+)\) (\d+) word 0"
    match = re.search(pattern, text)
    recent, max_items = map(int, match.groups())
    if len(ids) != len(masks):
        raise ValueError("mismatched group counts")
    read_gap = gap_reader(text)
    read_mask = prefix["digit_reader"](text)
    decoded = []
    for k, (idword, mword) in enumerate(zip(ids, masks)):
        start = previous = 0
        lists = [[] for _ in range(g)]
        for _ in range(max_items):
            if idword == 1:
                break
            ctx = int(start >= max(0, base + g*k - recent))
            span, idword = read_gap(idword, ctx)
            j = start + span - 1
            symbol, mword, _ = read_mask(mword)
            rot = (previous & -previous).bit_length() - 1 if previous else 0
            mask = ((symbol << rot) | (symbol >> (g - rot))) % (1 << g)
            if mask == 0:
                raise ValueError("union row with no members")
            for t in range(g):
                if mask >> t & 1:
                    lists[t].append(j)
            start, previous = j + 1, mask
        if (idword, mword) != (1, 1):
            raise ValueError("unconsumed compressed stream")
        decoded.extend(lists)
    return base, decoded
