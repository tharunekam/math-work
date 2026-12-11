#!/usr/bin/env bash
set -euo pipefail
# Run in this packet's directory. Original sources are in the preceding packet.
base=../generation63-merged-exact-census
sed 's/LO=50014263779329ULL,N=1ULL<<20/LO=50014264827905ULL,N=1ULL<<23/' "$base/merged.cpp" > merged.cpp
g++ -O3 -Wall -Wextra -std=c++17 merged.cpp -o merged
./merged > merged.log
for i in 0 1 2 3; do
  mkdir -p "shard$i"
  start=$((50014264827905+i*2097152))
  sed "s/START=50014263779329ULL,COUNT=1048576ULL/START=${start}ULL,COUNT=2097152ULL/" "$base/direct.cpp" > "shard$i/direct.cpp"
  (cd "shard$i"; g++ -O3 -Wall -Wextra -std=c++17 direct.cpp -o direct; ./direct > direct.log)
done
cat shard{0,1,2,3}/direct.tsv | cmp - merged.tsv
cat shard{0,1,2,3}/direct.tsv | sha256sum
sed 's/N=\[50014264142617,50014264227787\]/N=[50014270499911]/;s/==15$/==11/' "$base/minimizer.py" > minimizer.py
python3 minimizer.py > minimizer.log
sha256sum merged.cpp merged.tsv merged.log shard{0,1,2,3}/direct.{cpp,tsv,log} minimizer.py minimizer.log
