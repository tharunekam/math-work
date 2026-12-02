"""Two independent finite-prefix realizations of the stated fixed point."""
MORPHISM = {1: (1, 2), 2: (2, 3), 3: (1, 4), 4: (3, 2)}
LEFT = (0, 1, 2, 1, 3)
RIGHT = (0, 2, 3, 4, 2)


def substitute_prefix(length):
    if length < 0:
        raise ValueError("negative length")
    word = [1]
    while len(word) < length:
        word = [b for a in word for b in MORPHISM[a]]
    return word[:length]


def indexed_letter(index):
    if index < 0:
        raise ValueError("negative index")
    # From a_0=1, apply the binary-index transitions from most to least significant.
    state = 1
    for bit in bin(index)[2:]:
        state = (RIGHT if bit == "1" else LEFT)[state]
    return state


def checked_prefix(length):
    word = substitute_prefix(length)
    for index, letter in enumerate(word):
        if indexed_letter(index) != letter:
            raise AssertionError((index, letter))
    if length >= 16:
        assert "".join(map(str, word[:16])) == "1223231423141232"
    return word


if __name__ == "__main__":
    import argparse
    import hashlib
    import json
    from pathlib import Path
    parser = argparse.ArgumentParser()
    parser.add_argument("length", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    word = checked_prefix(args.length)
    content = " ".join(map(str, word)) + "\n"
    args.output.write_text(content)
    print(json.dumps({"length": len(word), "sha256": hashlib.sha256(content.encode()).hexdigest(), "independent_indexing_verified": True}))
