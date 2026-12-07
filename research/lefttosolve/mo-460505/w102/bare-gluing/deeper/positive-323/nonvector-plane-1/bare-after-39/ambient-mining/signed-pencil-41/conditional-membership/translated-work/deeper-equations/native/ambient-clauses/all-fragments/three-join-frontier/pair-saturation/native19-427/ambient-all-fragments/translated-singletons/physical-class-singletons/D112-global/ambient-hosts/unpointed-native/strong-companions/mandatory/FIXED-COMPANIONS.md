# Four impossible native marks before a pivot is chosen

For rooted sample 323 under D(112)=1637, the 2,987 bare short/short prohibitions leave 10,421 individual host markings with 26,582 candidate signed tables. Each table supplies three signed long families and four short directions. The original signed assignment requires 37 long families. The required donor and the original assignment fix the five short directions 1, 755, 778, 909 and 967.

A local table fails when one of its own shorts is incompatible with any required long, or one of its longs is incompatible with any of its own or the five fixed shorts. The input records each such short/long incompatibility with its canonical signed physical coordinates. This direct test eliminates 54 signed tables. Exactly four markings lose every table: (7343,6162), (105112,1794), (105112,3332), and (105145,6274). There are 10,417 individually eligible markings with 26,528 signed tables, including the compulsory donor with two orientations.

The geometric pairwise consistency sweep covers all 97 alternatives for native group 15. Its signed version covers 199 alternatives for each of the two donor orientations. In each of these 398 cases every unsatisfied native group retained at least one locally supported table. The remaining simultaneous selection across all native groups is open.

Use the decoded signed-families.txt from the accompanying strong-companions archive and the original full-unpointed.txt catalogue. The verifier checks both SHA-256 digests before interpreting either file and emits every coordinate witness.

```sh
python physical-companion-filter.py full-unpointed.txt signed-families.txt replay.json
cmp replay.json physical-companion-rejections.json
g++ -std=c++20 -O1 signed-domain.cpp -o signed-domain
./signed-domain full-unpointed.txt constraints.txt signed-replay.log 0 1 signed-families.txt
cmp signed-replay.log signed-root-group15.log
```
