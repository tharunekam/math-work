"""Check the length-eight description by an exhaustive finite automaton product."""
from collections import deque
from itertools import product

CORE = "101011"
BASE = CORE + "0"*7
STARTS = frozenset(range(len(BASE)))


def advance(states, bit):
    # The state is the next position in the minimum block. Its final white
    # tick can finish the block or supply extra white ticks before restart.
    result = set()
    for i in states:
        if BASE[i] != bit:
            continue
        if i == len(BASE)-1:
            result.update((0, i))
        else:
            result.add(i+1)
    return frozenset(result)


def read(word):
    states = STARTS
    for bit in word:
        states = advance(states, bit)
    return states


def binary_words(length):
    return map("".join, product("01", repeat=length))


def main():
    legal7 = {word for word in binary_words(7) if read(word)}
    legal8 = {word for word in binary_words(8) if read(word)}
    cycle = BASE * 2
    cycle_contexts = {cycle[i:i+7] for i in range(len(BASE))}
    cycle_edges = {cycle[i:i+8] for i in range(len(BASE))}
    assert len(cycle_contexts) == len(cycle_edges) == 13
    assert legal7 == cycle_contexts
    assert "0"*8 not in cycle_edges
    assert legal8 == cycle_edges | {"0"*8}
    # Every prefix below has an allowed seven-bit suffix and a nonempty set
    # of possible actual generator states. Prove all local edges preserve it.
    initial = {(word, read(word)) for word in legal7}
    seen = set(initial)
    frontier = deque(initial)
    edge_count = 0
    while frontier:
        word, states = frontier.popleft()
        for bit in "01":
            extended = word + bit
            if extended not in legal8:
                continue
            edge_count += 1
            new_states = advance(states, bit)
            assert new_states, f"locally allowed extension stuck at {extended}"
            new = (extended[1:], new_states)
            if new not in seen:
                seen.add(new)
                frontier.append(new)

    # One bad six-white gap is indistinguishable on windows of length 7.
    invalid = CORE + "0"*6
    twice = invalid * 2
    assert all(twice[i:i+7] in legal7 for i in range(len(invalid)))
    forbidden = [twice[i:i+8] for i in range(len(invalid)) if twice[i:i+8] not in legal8]
    assert forbidden == ["1"+"0"*6+"1"]
    assert read("0"*6 + CORE + "0"*6)

    print(f"Legal 7-bit contexts: {len(legal7)} / 128.")
    print(f"Legal 8-bit windows: {len(legal8)} / 256.")
    print(f"Reachable product states: {len(seen)}; checked product transitions: {edge_count}.")
    print("The unique bad 8-bit window in the primitive 12-cycle is " + forbidden[0] + ".")


if __name__ == "__main__":
    main()
