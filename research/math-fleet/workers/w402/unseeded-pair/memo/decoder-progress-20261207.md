# Exact reference decoding and completion

The new PackedMemo source implements byte lookup in the 256-byte chunks, bounded varints, factorial-rank permutation decoding, and the packed traversal cursor. The independent replay compared every one of the original 10,674 reference records and all 212,035 decoded image entries with the original unpacker. All 76,512 reference bytes were consumed. The original reference digest remains c0144dcb01c23b39393435cb12ae03e190493e3553f9d754ba3558731c2aa24a.

The final packed cursor is 186528929344327119. It contains pivot-bit offset 462287, reference-byte offset 76510 after the two-byte header, and last reference position 169647. The replay also checked 2,688 pivot boundary examples.

MemoResult adds a Boolean completion check whose soundness follows from the accepted invariant-aware traversal theorem. It avoids putting the large final cache tree into a public theorem statement. Both new Lean modules await their ordinary-kernel checks.

The generator and pruning sample now take an explicit original-input directory. The generator reproduced all 353,402 bytes of GraphMemoData.lean with SHA-256 b93216b69cd57b14ea46f011b806bb65f9032826583be55b3de6642f7dce46da. The repeated sample matched all 109 prior graph rows, initial and remaining masks, and operation counts, totaling 18,402 targeted calls and 28,086 full endpoint calls.

The original 120-second TargetPruning attempt produced no diagnostics and no compiled object. Its actual failed receipt is retained. A longer 350MB-capped strict native check is running. The complete compact graph proof still requires the concrete decoder and child-coverage composition, followed by its genuine full finite Lean replay.

At 04:35:06Z the original signed W402 transaction returned HTTP 200 with the same six queued rows 52016–52021 and raw digest 1610e5a70fd2ba638ccae771c2b34703a2d9a30f8b9959b697dd623085a796e3. The independent clean four-file Windows job 47735913546 has reached the unchanged upstream checker.
