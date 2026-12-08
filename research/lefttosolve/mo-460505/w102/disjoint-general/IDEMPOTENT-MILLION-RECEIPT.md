# Idempotent and reduced-equation independent replay to one million

Compiler: g++ (Debian 14.2.0-19) 14.2.0. Both exact runs completed without assertion failures or ROOT output. The idempotent compiler emits a misleading-indentation warning for a continue followed by an increment; the increment occurs only after the filter passes.

```
g++ -O3 -std=c++17 -Wall -Wextra idempotent_scan.cpp -o idempotent_scan
./idempotent_scan 1000000
k=100000 nontrivial_idempotents=578580 congruent=0 roots=0
k=1000000 nontrivial_idempotents=7185684 congruent=0 roots=0

g++ -O3 -std=c++17 -Wall -Wextra reduced_scan.cpp -o reduced_scan
./reduced_scan 1000000
k=500 pairs=36976 primitive=17384 positive=17384 roots=0
k=1000 pairs=90992 primitive=42634 positive=42634 roots=0
k=10000 pairs=1604247 primitive=748380 positive=748380 roots=0
k=100000 pairs=24907949 primitive=11610085 positive=11610085 roots=0
k=1000000 pairs=357124552 primitive=166500122 positive=166500122 roots=0
```

Elapsed times 0.352 and 24.482 seconds, respectively.

SHA-256:
```
a16c012b04005602789a8582c90738b3ff136404438d3e0673104a0c9574bec8  idempotent_scan.cpp
4acca3977d4e9cf54d068e93a7a42f4118f24cc8ca39fb694baeb8e5cce0a7bc  idempotent.log
b45f87928fea5fc1ee4c7c51af46276f4ff6ee16c5a2ffacdb034d5249b9a7bf  reduced_scan.cpp
d79f044b52d64a53afb9b7a8eaf0366fd6bf0d3f1244df1df54c1956f18117dc  reduced-million.log
```

The local Git blobs for the executed source files are 9040d6f0c37e30a43b867bf27f3cd32026cdbc3d and 90e8d9b120c3fe152c607b90c3d747e5eaf94860. The latter was already read back at 9211fdb6d364a05b77683fa492c1d4af4eb93f21.
