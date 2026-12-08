# Single-A roster census: execution and continuation receipt

The proof is d5c4a80e2f80a763722f4ad8cb264111869be068. Published sources, read back with exact local Git blob hashes:
- connected.py at be1441c2c62944be1c7343d80467b50295b35c54, blob 9dc58a56609b5ae56eb36dffd7a481a853388bca
- single_roster.py at e97aa5c3be234c6ad2eaea633185be50094c7e8f, blob 2e6daac368f896f296154229c5e94c20e0be0487
- single_replay.cpp at ec59c1f5487fbef759bc191384632639bcaba9aa, blob 2da0935078799721653a59f852e7484ed328fda4

Reproduce in this directory using Python 3.13.5, NumPy 2.3.5 and GCC 14.2.0:
```sh
export PYTHONPATH=../disconnected-rank6
export OPENBLAS_NUM_THREADS=1
python connected.py > connected.log
python - <<'PY'
import json
with open('connected-input.txt','w') as f:
 for ri,row in enumerate(json.load(open('connected.json'))):
  s=row['matchings'];L=row['L']
  for y,ps in row['factors']:
   for p in ps:print(ri,*s,*(L[str(i)] for i in s),*y,p,file=f)
PY
g++ -O3 -std=c++17 single_replay.cpp -o single_replay
./single_replay > single-replay.log 2>single-replay-summary.log
for i in 0 1 2 3; do
  SHARDS=4 SHARD=$i python single_roster.py > single-shard-$i.log
done
python - <<'PY'
import json
r=[]
for i in range(4):
 for ri,Y,p,a in json.load(open('single-results-'+str(i)+'.json')):
  s,d,n,z=a;w=z[-1][:2] if s=='empty' else [0,0]
  r.append(' '.join(map(str,[ri,*Y,p,s,d,*w])))
c=open('single-replay.log').read().splitlines()
assert len(r)==len(c)==len(set(r))==len(set(c))==932
assert set(r)==set(c)
PY
```
All final commands and exact-record comparisons exited 0. The four Python shards ran independently on disjoint row indices. The C++ summary is exactly:
```
base 2
empty 730
pass 200
```
Exact scientific stdout SHA-256 353eb1dc693141c264d1b4756ddabebf4d354eaf74c7172faff95dfb87d70ca0; Git blob 6188d7c9f3709b6d2dc078fa8d0759162991f0c0. Reconstructed connected.json SHA-256 2d6f07a7f6ae3b4229136eb9219378e157c97fa2326edfd8968ef2b5c2f25c41; connected-input.txt SHA-256 031475257aad97dd5f2502f23229d748f2ae2eabbbe4380f3ead08859da62736. The three dependency files domains.py, disconnected.py, rank6.py are the executed blobs 038ccb57336d2ccbbdacfd9e0c4f780c8c7e4b12, 114ac54e0dcbb2b6cb31b05372ecc9190332b082, 16c1cc286242dc8e94bc027ed9e45e204c0681c0, respectively.

Zero-based line indices of surviving records in the frozen connected-input.txt (same line indices in single-replay.log):
75,118,119,120,121,122,123,124,125,126,133,146,147,148,149,150,151,152,153,154,203,204,205,206,207,208,209,210,211,212,214,215,216,217,218,235,236,237,238,239,240,241,242,293,294,295,296,297,298,299,457,458,459,460,461,462,463,464,500,501,502,503,504,505,506,507,508,509,518,519,520,521,522,523,524,525,552,553,554,555,556,557,558,559,560,561,562,563,564,565,566,567,568,569,570,571,572,573,586,587,588,589,590,591,592,593,594,595,596,597,598,599,600,601,619,620,621,622,623,624,625,626,627,628,669,670,671,672,673,674,675,676,677,678,687,688,689,690,691,692,693,694,695,696,697,698,699,700,701,702,703,704,705,706,707,708,722,723,724,725,726,727,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,769,779,788,789,792,805,821,822,834,847,863,864,871,872,886,887,901,902.

Base rejections: 21 and 447. Every other index is an empty mandatory single-A host witness. These 200 records are an upper bound on the combined surviving connected domain, not a claim that each passed the earlier joint pair-roster packing. Exact roster propagation and simultaneous single-A host completion are next. No construction or unrestricted proof is claimed.
