# Preserved prefix pilot v1 resource failure

[Run 47423807134](https://github.com/tharunekam/math-work/actions/runs/47423807134), job 145358950843, checked commit 1675395c48242cdd675f39368a4eea004e976634. The complete artifact passed independent integrity verification; the whole proof request correctly failed.

The 4,500,000-KiB process RSS guard stopped two previously accepted, broad-import dependencies before the new proof modules ran. Geometry35 reached 5,420,428 KiB after 1.1668 seconds; Component35Review reached 5,393,724 KiB after 1.1667 seconds. Both exited -15 with process_rss_limit, without compiler errors or recorded cgroup OOM events. The generated CatalogInput35 compiled in 93.574 seconds with peak RSS 3,709,036 KiB. Only 16 axiom reports were available.

All new wrapper, bridge, and interval modules were skipped. This failure supplies no timing or memory evidence about their proof batches. The v2 request retains all 19 source/module records, the 623 probe rows and 215-block interval plan, source time caps, one compiler, two CPUs, and the 6-GiB hard container cap. Its separately pinned process guard is 6,000,000 KiB, above the observed import baseline and below the 6,291,456-KiB hard cap.

Raw receipt: 38,253 bytes, SHA-256 bd506ecd81bfc90c129c3976c013c6fb959609c3aec28b484272c02617b47bf9. Artifact: 30,797,388 bytes, SHA-256 b437411b040b832bf9106cab64883841103590bcf7f04ae5ed112e7e47ee0577.

No new Lean theorem is accepted from this failed request. official_checked, full_root_accepted, and publication_ready remain false.
