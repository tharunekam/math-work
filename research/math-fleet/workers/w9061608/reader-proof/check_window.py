"""Compare the page-window formula and a scalar big-endian stream decoder."""
import json
from itertools import product

def window(page, bits, offset, width):
    index, used = divmod(offset, bits)
    remaining = bits - used
    if width <= remaining:
        return (page[index] >> (remaining - width)) % (1 << width)
    tail = width - remaining
    return ((page[index] % (1 << remaining)) << tail) + (page[index + 1] >> (bits - tail))

def take(page, bits, offset, width, initial):
    value = initial
    for position in range(offset, offset + width):
        index, used = divmod(position, bits)
        value = 2 * value + ((page[index] >> (bits - 1 - used)) & 1)
    return value, offset + width

counts = {'single_page': 0, 'crossing': 0, 'zero_width': 0}
for size in range(1,6):
    for left, right in product(range(1 << size), repeat=2):
        # Rotate the words once to exercise nonzero starting page indices.
        pages = [left, right, left]
        for offset in range(2 * size):
            for width in range(size + 1):
                value = window(pages, size, offset, width)
                for initial in (0, 1, 5, 2**131 + 7):
                    answer = (2**width * initial + value, offset + width)
                    assert take(pages, size, offset, width, initial) == answer
                    counts['single_page' if width <= size - offset % size else 'crossing'] += 1
                    counts['zero_width'] += width == 0

# The production crossing formula depends on the next page's high bits being zero.
bad_words = [0, 1 << 4096]
counterexample = {
    'scalar': take(bad_words, 4096, 4095, 2, 0)[0],
    'window': window(bad_words, 4096, 4095, 2),
}
assert counterexample == {'scalar': 0, 'window': 2}

print(json.dumps({'cases':counts, 'unbounded_page_counterexample':counterexample}, sort_keys=True))
