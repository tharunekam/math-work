# Harmonic slopes on the six-square problem

We enumerated every primitive ordered triple of positive distinct coefficients with harmonic middle term, that is, 2ac=b(a+c), and smallest coefficient a≤512. The three roots −1/a, −1/b, −1/c are in arithmetic progression. The associated smooth elliptic curves all have j-invariant 1728.

For any such triple, write c/a=v/u in lowest terms with 0<u<v. The harmonic condition forces the common ratio of (a,b,c) to be (u(u+v), 2uv, v(u+v)). The gcd is gcd(u+v,2), since u and v are coprime. Dividing by that gcd gives the unique primitive triple in the ratio. The cap implies u(u+v)≤1024. Independently, given a, positive c is possible only for a<b<2a and c=ab/(2a−b). The direct divisibility enumeration produced exactly the same 1,540 triples.

The generalized Pell projection in ../signature/prerequisites tested the original three-factor equation through x≤10^100 on all 1,540 triples. Exactly six models had one positive square input, and the other 1,534 had none in this range. Their ordinary integer ordinates are in summary.json. All 50,462,720 model–input pairs with positive x≤32,768 were separately checked with GMP using the preexisting independent implementation ../published-j-origins/replay_marks.cpp. This does not constrain larger inputs or the choices a>512.

Run from this directory with Python 3, SymPy, g++ and GMP installed.

```sh
python3 -B harmonic.py 512 100 models.jsonl.gz
python3 -B replay.py 512 > summary.json
```

The two compressed result streams are the per-model Pell outputs and the independent small-window table. A rerun of harmonic.py can change the gzip timestamp while leaving all decompressed rows identical. The pre-existing Pell and C++ dependencies are pinned in prerequisites.sha256. The exact canonical six-input goal is still open.
