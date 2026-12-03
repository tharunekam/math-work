# C2 base-free tree bodies

The two JSON files contain complete, immediate tree inventories for GitHub's create-tree endpoint. Each body consists of a single `tree` array. The payloads use existing object IDs exclusively and contain no file contents. They are prepared for the owner fork `tharunekam/open-math-agents`.

| Body in request order | Entries | Compact REST body | Expected Git tree |
|---|---:|---:|---|
| `proofs.json` | 37,740 blobs | 4,698,588 bytes | `bd2d3a1277b5c9645d36135f75f3f96eca3bd243` |
| `root.json` | 16 blobs, 17 trees | 3,322 bytes | `7d2d253bf4e22854f2b5e6bbaa1655dd55fd690a` |

The candidate commit is `c70e934a2b4605746b8c467079ff16b3a13d48e2` and the single canonical parent is `fc3b32490b13830828225e2c908b8b77b3d5c074`. All 37,739 parent proof entries retain their exact name, mode, object type and object ID. The only addition is parker-spec’s 8,318-byte proof with blob `842159e2f3c82cd74ea028bdf4c43f8f0d5d7acf`. The root retains 32 unchanged immediate entries and updates only its `proofs` subtree pointer. Object IDs, payload SHA-256 digests and the complete root and source delta appear in `identity.json`.

Running `python3 -B prepare.py` reads the local immutable C2 object database, recreates the two files, decodes both JSON arrays back to native binary Git trees and compares each byte to the original object. Independent SHA-1 re-encoding and native Git hashing reproduce both expected IDs. The generator performs no repository, ref or network writes.

## Feasibility

GitHub documents that omitting `base_tree` creates an object from the supplied entries alone. Its create-tree reference supplies no maximum POST item count or byte size. The documented 100,000-item and 7 MB bound describes recursive **GET** results. Use both complete arrays unchanged; omission of an inherited entry would change the tree. [GitHub create-tree and get-tree reference](https://docs.github.com/en/rest/git/trees#create-a-tree)

This is a technically supported but time-sensitive route. The repository already exceeds GitHub's recommended width of 3,000 entries in one directory by a factor of 12.58. GitHub documents a nominal 10-second REST processing timeout. The 4.70 MB body can take server work across 37,740 object references and the create response can include a large list of entries. Omitting the parent tree changes the shape of the request; it provides no guaranteed reduction in server time. A hard POST size failure or connector limit at these sizes has not been established. [Repository limits](https://docs.github.com/en/repositories/creating-and-managing-repositories/repository-limits) · [REST timeout policy](https://docs.github.com/en/rest/using-the-rest-api/troubleshooting-the-rest-api#timeouts)

I tested local transport into the available code-mode runtime. Thirty-six bounded ASCII reads of up to 131,072 bytes reconstructed the entire 4,698,588-byte source exactly on JSON parse and reserialization. The compact connector arguments `repository_full_name` and `tree_elements` occupy 4,698,650 bytes; an encoder using Python’s default JSON whitespace would emit 5,000,572 bytes of connector arguments or 5,000,508 bytes of REST body. The connector's declared arguments permit a full array with the base omitted; no array limit is declared. This validates local preparation and request assembly. Throughput and admission on the remote connector were untested.

A single authorized first request can attempt only the proofs object. A returned SHA matching the expected proofs tree, or a separate positive read of that exact tree after an uncertain response, establishes the prerequisite for the small root request. A distinct returned SHA stops the sequence. A timeout still requires readback. The two tree objects alone create no commit, move no branch and establish no new proof verdict or publication status.
