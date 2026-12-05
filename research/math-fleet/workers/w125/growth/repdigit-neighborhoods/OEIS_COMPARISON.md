# Comparison with the published OEIS records

The official table of the smallest A087597 member at each decimal length identifies Sean A. Irvine as its author. Its header says that jOEIS generated it on December 2, 2026, at 07:29:59. The source sequence record was revised December 1, 2026. The authenticated table gives the following comparison.

| Decimal length | Published A087599 minimum | W125 member | Comparison |
|---:|---:|---:|---|
| 22 | 2240209770490429892560 | 2240209770490429892560 | Exact match to the published minimum |
| 23 | 11761708997091308611476 | 55477237792607445421971 | Larger than the published minimum |
| 23 | 11761708997091308611476 | 55576419821172461672385 | Larger than the published minimum |

The published 23-digit minimum is $T(153373459223)$ and its digit transform is $615678102798238250331=T(35090685453)$, as independently checked by integer square roots and decimal-string differences. The two larger witnesses were found in disjoint targeted windows. Their equality or inequality with the published minimum establishes the comparison in the table. The comparison alone cannot establish that an integer has never appeared in another publication. [A087599 b-file](https://oeis.org/A087599/b087599.txt) · [OEIS source record](https://github.com/oeis/oeisdata/blob/main/seq/A087/A087599.seq)

The official A087600 entry gives the *largest* member at each length. Its December 1, 2026 revision lists 21 terms, ending at 928235347027573337061. Its extension note credits terms 20 and 21 to Sean A. Irvine. The independent W125 census through input 150000000000 covers every 22-digit triangular number, finding exactly the one 22-digit value above. It therefore identifies the next maximum, A087600(22), as 2240209770490429892560. [A087600 record](https://oeis.org/A087600) · [Official source](https://github.com/oeis/oeisdata/blob/main/seq/A087/A087600.seq) · [Independent census](https://github.com/tharunekam/math-work/actions/runs/47499889371)

## File authentication

The official “files/A087/b087599.txt” Git blob is an LFS pointer with object ID SHA-256 “ec09e09967fd62942936b03bb7e3b11bed418c2c00deb5b6168d9c8b359e5ee1” and declared size 460 bytes. The complete file was downloaded from OEIS's own LFS service and independently matched both attributes. The Git object identities for the A087599 and A087600 sequence records are respectively “69d0bcb55e0343a8e1bed5683571b46431702017” and “0d6942ed689624317ced704572f9771c264f1b1d”. The LFS pointer's Git blob ID is “e02a2cfb6fff34cf1608d675b53309e4f374bd92”. [Official LFS configuration](https://github.com/oeis/oeisdata/blob/main/.lfsconfig) · [File pointer](https://github.com/oeis/oeisdata/blob/main/files/A087/b087599.txt)

For a one-file replay, run the following in a fresh temporary Git repository.

~~~sh
git init -q
git config remote.origin.url https://github.com/oeis/oeisdata.git
git config lfs.url https://oeis.org/lfs/
cat > table.pointer <<'EOF'
version https://git-lfs.github.com/spec/v1
oid sha256:ec09e09967fd62942936b03bb7e3b11bed418c2c00deb5b6168d9c8b359e5ee1
size 460
EOF
git lfs smudge b087599.txt < table.pointer > b087599.txt
echo 'ec09e09967fd62942936b03bb7e3b11bed418c2c00deb5b6168d9c8b359e5ee1  b087599.txt' | sha256sum --check
tail -5 b087599.txt
~~~
