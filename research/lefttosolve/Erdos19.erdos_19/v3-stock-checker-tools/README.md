# Symbolic diagnostic for the fixed physical H3 proof

`E19FiveChecksImplyH3.lean` proves that the four concrete palette checks and the concrete representative-regularity check imply the physical H3 statement. The five finite checks are ordinary theorem premises in this diagnostic. Its only other finite decisions are the two existing, 13-by-13 point-pair identities. This permits direct diagnosis of the geometric and physical bridge separately from the expensive final evaluations.

The complete submitted-path source on worker revision `a9327d426848a74a37a1621e554bbc5b73fd6023` discharges all five premises using `decide +kernel`. `render-stock.py` reconstructs that file from the original physical and geometric Git objects. Run it as follows from a checkout of math-work that has fetched both worker and working branches.

```sh
python3 render-stock.py . /path/to/E19V3PhysicalClosure.lean /tmp/H3.lean
```

The expected complete H3 source is 497,544 bytes, SHA-256 `320cf5e7b81049316cd1cbc71d61f908cdef86475461bc377ca2e3c550d8481c`. Its independent original stock run is `48230074373`.
