# All 110 signed-publisher enrollments, 2026-12-05

The 110 entries in central main bba72be37234317ff77c6d0bf4c7ff80b0c11626 account for 17,684,699 original source bytes. For each entry, an independent Git replay checks the file's blob and SHA-256, the exact official verdict JSON hash, the matching target, zero reported errors, and an accepted verdict. These are proof-check decisions. Signed service priority, PR filing and canonical acceptance are separately observed.

At 2026-12-05T16:14:40.700149+00:00 canonical main cecfaa30a3a051bed13c56bb1654a58f893f4778 and the public queue/pending services gave the following mutually exclusive dispositions.

|Disposition|Count|
|---|---:|
|same bytes on canonical main|14|
|site-reported open PR priority|13|
|signed site priority|64|
|missing official canonical prerequisite|14|
|designated publisher holds this exact earlier open PR|4|
|already filed at an open PR|1|

Of the five records without site priority and with all required canonical parents present, four have a different, older foreign PR tied to the designated publisher's explicit hold at that exact path. The fifth, MO 489584, is our existing open single-file PR 193210. Every cited PR was independently reread, including its complete changed-path listing. This audit gave an optimistic staging pass all unblocked accepted parents in arbitrary order, ignoring the publisher's capacity restriction. The 14 rows with missing official prerequisites still cannot stage. The central manifest declares 12 pairs and two larger groups.

Erdős 853 is the only enrolled shorter proof with a different incumbent and no active queue/pending row in this snapshot. The official proof length program measures the owner at 1155, incumbent at 1578 and foreign PR 105856 at 2263. The owner succeeds versus either, and the foreign version fails against canonical. The signed publisher expressly holds this exact path while 105856 is open. PR 105856 was independently open at head 265180407f94aa3eca97e2ce60e039c5dfd3085d, with one added proof d2bf495359cad972545f7596e64d1272d6f09487. No duplicate filing was made.

Run `python registry-110/verify_registry_sources.py registry-110` to refetch every enrolled original and receipt. Run `python registry-110/classify_archive.py registry-110` to rederive the disposition table from the preserved observations and the fresh registry.json. The twelve older source destinations outside this central registry were independently covered in HISTORICAL-122-REPLAY.md and prior placement records. Recheck live services before acting on later changes.
