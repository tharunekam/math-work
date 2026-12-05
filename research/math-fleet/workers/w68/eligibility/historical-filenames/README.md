# Historical reduction filename verification

The source archive for run 47498682840 contains 11,824 distinct reduction directories from the fleet’s cross-repository inventory. This check rehashes each complete native Git tree, tests eight exact target names and records all reduction filenames ending in R01 through R09. It includes both numbered spellings accepted by the project linter. It records the original object ID, byte length and each matched mode and blob.

The original archive SHA-256 is 88823c40ca1b5857898f904606284aa0ac4fa56ca437c9fd8c0f2ed491391193. The sorted 11,824-tree manifest SHA-256 is 81d1ef3cb4cf06a44348e1ee2634580aacee20d91a89cb06539be55f913fab48. The first ten source trees passed a native pilot. Shard 0 runs in the worker workspace. The hosted checker runs shards 1, 2 and 3. A missing object remains an open check. The result covers reduction filenames at the pinned historical revisions, and current pull requests and worker ownership have their own receipts.
