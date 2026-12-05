"""Reconstruct the complete three-digit local gap by independent finite enumeration."""
import json


def transform(word):
    return int("".join(str(abs(int(a)-int(b))) for a,b in zip(word,word[1:])))


def triangle(n):
    return n*(n+1)//2


tri_mod_5={triangle(n)%5 for n in range(10)}
endings={y:[] for y in range(1000)}
for suffix in range(10000):
    word=f"{suffix:04}"
    endings[transform(word)].append(word)
triangular_suffixes={triangle(j)%1000 for j in range(2000)}
gap=[y for y,words in endings.items() if y in triangular_suffixes and words
     and all(int(s)%5 not in tri_mod_5 for s in words)]
assert gap==[916,920,925,970,975,986]
rows=[{"output_suffix":y,"input_suffixes":endings[y],
       "j_classes_mod_2000":[j for j in range(2000) if triangle(j)%1000==y]} for y in gap]
assert len({j for row in rows for j in row["j_classes_mod_2000"]})==24
print(json.dumps(rows,indent=2))
