"""Complete fixed-point factor languages and centered residue decoders."""

from collections import Counter
import hashlib
import json
from pathlib import Path


RULES = dict(zip("1234", ("12","23","14","32")))


def substitute(word):
    return "".join(RULES[x] for x in word)


def factors(word, size):
    return {word[i:i+size] for i in range(len(word)-size+1)}


def language(size):
    word = "1"
    while len(word) < size:
        word = substitute(word)
    current = factors(word,size)
    while True:
        next_set = {u for v in current for u in factors(substitute(v),size)}
        assert current <= next_set
        if next_set == current:
            return current
        current = next_set


def decoder(modulus, radius):
    lang = sorted(language(2*radius+1))
    table = {}
    for w in lang:
        signature = "".join(str(int(c) % modulus) for c in w)
        if signature in table and table[signature] != w[radius]:
            raise ValueError("Residue class does not decode the center")
        table[signature] = w[radius]
    return {"modulus":modulus,"radius":radius,"size":len(lang),"table":table,
            "factor_language_sha256":hashlib.sha256(("\n".join(lang)+"\n").encode()).hexdigest()}


if __name__ == "__main__":
    first = next(length for length in range(1,100)
                 if all(set(word) == set(RULES) for word in language(length)))
    prev = sorted(word for word in language(first-1) if set(word) != set(RULES))
    result = {"decoders":[decoder(2,6),decoder(3,2)],"all_four_in_any_length":first,
              "one_shorter_missing_letter_examples":prev[:2],
              "exact_factor_count_at_threshold":len(language(first))}
    Path(__file__).with_name("residue-tables.json").write_text(
        json.dumps(result,sort_keys=True,indent=2)+"\n")
    print("all four",first,"previous failures",len(prev))
    print([(r["modulus"],r["radius"],r["size"],len(r["table"])) for r in result["decoders"]])
