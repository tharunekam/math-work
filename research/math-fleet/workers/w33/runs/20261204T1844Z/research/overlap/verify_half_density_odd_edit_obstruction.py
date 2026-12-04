"""Finite exact checks of the alternating-layer and filled-direction family."""

import collections
import itertools
import json
import math
import sys


def edge(x, y, filled):
    difference = x ^ y
    assert difference.bit_count() == 1
    if filled and difference == 1:
        return True
    return min(x.bit_count(), y.bit_count()) % 2 == 0


def graph(n, filled):
    return {(x, x | (1 << i)) for x in range(1 << n) for i in range(n)
            if not (x >> i) & 1 and edge(x, x | (1 << i), filled)}


def face_histogram(n, filled):
    result = collections.Counter()
    for i, j in itertools.combinations(range(n), 2):
        for x in range(1 << n):
            if x & ((1 << i) | (1 << j)):
                continue
            corners = [x, x ^ (1 << i), x ^ (1 << i) ^ (1 << j), x ^ (1 << j)]
            bits = [edge(corners[k], corners[(k + 1) % 4], filled) for k in range(4)]
            count = sum(bits)
            assert count < 4
            if count == 2:
                assert bits[0] != bits[2]
                result["2_adjacent"] += 1
            else:
                result[str(count)] += 1
    return dict(sorted(result.items()))


def main():
    results = []
    for n in range(2, 9):
        size = 1 << n
        half = graph(n, False)
        filled = graph(n, True)
        assert half <= filled
        assert len(half) == n * (1 << (n - 2))
        assert len(filled) == (n + 1) * (1 << (n - 2))
        assert len(filled - half) == 1 << (n - 2)
        h_faces = face_histogram(n, False)
        j_faces = face_histogram(n, True)
        assert h_faces == {"2_adjacent": math.comb(n, 2) * (1 << (n - 2))}
        expected_j = {"3": (n - 1) * (1 << (n - 2))}
        if n > 2:
            expected_j["2_adjacent"] = math.comb(n - 1, 2) * (1 << (n - 2))
        assert j_faces == expected_j
        stars = [sum(1 << i for i in range(n) if edge(x, x ^ (1 << i), True))
                 for x in range(size)]
        degrees = [mask.bit_count() for mask in stars]
        star_choices = 0
        legal_choices = 0
        maximum_choices = 0
        for x in range(size):
            assert stars[x] & 1
            omitted = ((1 << n) - 1) ^ stars[x]
            clique = omitted | 1
            conflict_pairs = []
            even_faces = 0
            for i, j in itertools.combinations(range(n), 2):
                y = x ^ (1 << i) ^ (1 << j)
                actual = edge(x ^ (1 << i), y, True) and edge(x ^ (1 << j), y, True)
                expected = bool((clique >> i) & 1 and (clique >> j) & 1)
                assert actual == expected
                retained = (edge(x, x ^ (1 << i), True) + edge(x, x ^ (1 << j), True)
                            + edge(x ^ (1 << i), y, True) + edge(x ^ (1 << j), y, True))
                even_faces += retained % 2 == 0
                if actual:
                    conflict_pairs.append((1 << i) | (1 << j))
            assert even_faces == math.comb(n - 1, 2)
            s = stars[x].bit_count() - 1
            assert degrees[x ^ 1] == n - s
            outside = [degrees[x ^ (1 << i)] - ((stars[x] >> i) & 1) for i in range(n)]
            current_weight = sum(outside[i] for i in range(n) if (stars[x] >> i) & 1)
            for i in range(1, n):
                if (omitted >> i) & 1:
                    assert degrees[x ^ (1 << i)] == n - 1 - s
            for mask in range(1 << n):
                star_choices += 1
                legal = not any(mask & pair == pair for pair in conflict_pairs)
                assert legal == ((mask & clique).bit_count() <= 1)
                if not legal:
                    continue
                legal_choices += 1
                assert mask.bit_count() <= degrees[x]
                if mask.bit_count() == degrees[x]:
                    maximum_choices += 1
                    assert sum(outside[i] for i in range(n) if (mask >> i) & 1) == current_weight
        energy = sum(d * d for d in degrees)
        face_count = math.comb(n, 2) * (1 << (n - 2))
        assert energy == 2 * n * len(filled) - 2 * face_count
        assert sum((2 * d - n) ** 2 for d in degrees) == n * size
        assert n + 2 * math.comb(n - 1, 2) == (n - 1) ** 2 + 1
        for z in range(1 << (n - 1)):
            for i in range(n - 1):
                other = z ^ (1 << i)
                sign = 1 if edge(z, other, False) else -1
                tau_z = (-1) ** math.comb(z.bit_count(), 2)
                tau_other = (-1) ** math.comb(other.bit_count(), 2)
                assert sign == tau_z * tau_other
                assert (1 if edge(z << 1, other << 1, True) else -1) == sign
                assert (1 if edge((z << 1) | 1, (other << 1) | 1, True) else -1) == -sign
        results.append({
            "dimension": n, "vertices": size, "half_edges": len(half),
            "filled_edges": len(filled), "half_face_histogram": h_faces,
            "filled_face_histogram": j_faces,
            "filled_degree_histogram": dict(sorted(collections.Counter(degrees).items())),
            "filled_energy": energy, "filled_defect": 0,
            "star_choices_checked": star_choices, "legal_star_choices": legal_choices,
            "maximum_star_choices_all_same_energy": maximum_choices,
            "incident_even_faces_every_vertex": math.comb(n - 1, 2),
            "signed_constant_vector_norm_squared": n * size,
            "signed_operator_norm_squared_formula": (n - 1) ** 2 + 1,
        })
    print(json.dumps({
        "command": "python w33-research/overlap/verify_half_density_odd_edit_obstruction.py",
        "python": sys.version.split()[0], "exit_status": 0, "results": results,
        "scope": "Exact family and star checks; edit bound uses proved odd-face theorem, no unrestricted root claim.",
    }, indent=2))


if __name__ == "__main__":
    main()
