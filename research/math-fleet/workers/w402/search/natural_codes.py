"""Store 64 graph-certificate rows per block using canonical binary prefix trees."""
from collections import Counter
from heapq import heapify, heappop, heappush

ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"


def tokens(digits):
    previous = [-1] * len(digits)
    latest = {}

    def key(i):
        return tuple(digits[i:i + 3])

    def remember(i):
        if i + 3 <= len(digits):
            k = key(i)
            previous[i] = latest.get(k, -1)
            latest[k] = i

    position = 0
    result = []
    while position < len(digits):
        start = latest.get(key(position), -1)
        best = distance = 0
        for _ in range(64):
            if start < 0 or position - start > 4095:
                break
            length = 0
            while (length < 258 and position + length < len(digits)
                   and digits[start + length] == digits[position + length]):
                length += 1
            if length > best:
                best, distance = length, position - start
                if best == 258:
                    break
            start = previous[start]
        if best < 3:
            result.append(digits[position])
            best = 1
        else:
            result.append((best, distance))
        for i in range(position, position + best):
            remember(i)
        position += best
    return result


def prefix_codes(counts, alphabet):
    """Frequency and minimum constituent symbol determine the merge order."""
    queue = [(weight, label, label) for label, weight in counts.items() if weight]
    if not queue:
        raise ValueError("empty prefix tree")
    heapify(queue)
    while len(queue) > 1:
        left, right = heappop(queue), heappop(queue)
        heappush(queue, (left[0] + right[0], min(left[1], right[1]), (left[2], right[2])))
    widths = {}

    def visit(node, depth):
        if isinstance(node, int):
            widths[node] = max(depth, 1)
        else:
            visit(node[0], depth + 1)
            visit(node[1], depth + 1)

    visit(queue[0][2], 0)
    tree = [[None, None]]
    codes = {}
    value = previous_width = 0
    for label, width in sorted(widths.items(), key=lambda item: (item[1], item[0])):
        if width >= 32:
            raise ValueError("code exceeds Lean prefix-reader depth")
        value <<= width - previous_width
        node = reverse = 0
        for index in range(width):
            bit = (value >> (width - 1 - index)) & 1
            reverse |= bit << index
            if index + 1 == width:
                if tree[node][bit] is not None:
                    raise ValueError("prefix collision")
                tree[node][bit] = label
            else:
                if tree[node][bit] is None:
                    tree[node][bit] = alphabet + len(tree)
                    tree.append([None, None])
                node = tree[node][bit] - alphabet
        codes[label] = (reverse, width)
        value += 1
        previous_width = width
    return [[label or 0 for label in pair] for pair in tree], codes


def natural_tables(words):
    blocks = []
    items, offsets = Counter(), Counter()
    for start in range(0, len(words), 64):
        seq = []
        for word in words[start:start + 64]:
            seq.extend(ALPHABET.index(c) for c in word)
            seq.append(64)
        stream = tokens(seq)
        blocks.append(stream)
        for item in stream:
            if isinstance(item, int):
                items[item] += 1
            else:
                length, distance = item
                items[62 + length] += 1
                offsets[distance.bit_length() - 1] += 1
    item_tree, icodes = prefix_codes(items, 321)
    offset_tree, ocodes = prefix_codes(offsets, 20)
    packed = []
    for stream in blocks:
        fields = []
        for item in stream:
            if isinstance(item, int):
                fields.append(icodes[item])
            else:
                length, distance = item
                width = distance.bit_length() - 1
                fields.extend((icodes[62 + length], ocodes[width], (distance - (1 << width), width)))
        word = used = 0
        for field, width in fields:
            word |= field << used
            used += width
        packed.append((len(stream), word))
    return item_tree, offset_tree, packed


def lean_table(name, entries, hexadecimal=False):
    body = ",\n  ".join(f"({a},{hex(b) if hexadecimal else b})" for a, b in entries)
    return f"private def {name} : Array (ℕ × ℕ) := #[\n  {body}]"
