# The (76,90,111) configuration is exhausted

For N=67 with one separated pair, the exceptional board of normalized side 111 had 9,335 area-compatible inventories. The first geometric search left 681. All contain exactly ten ordinary scales. The two other squares therefore each contain eleven scales, since neither admits a known order-ten or smaller packing and the complete scale-33 extension added none.

For each of those 681 inventories, split its remaining 22 scales according to the two exact areas. The meet-in-the-middle search enumerates every split once by the membership mask of the 76-square, with the 90-square fixed as its complement. The two necessary signed stripe tests leave 14,395 assignments, involving 2,149 distinct 76-square and 9,520 distinct 90-square inventories. Reusing the search result for each identical inventory preserves all possible assignments.

At 2,400 nodes per candidate on side 90, 3,749 assignments remained. At 24,000 nodes per candidate on side 76, ten remained, involving seven different side-90 inventories. All seven were exhausted at the same final budget. No assignment or exceptional inventory remains. Run `node replay-side-111-partners.mjs` from the paired-dominoes directory.

The three remaining normalized configurations are (78,112,87), (72,102,103), and (66,104,105), each with its exceptional side listed last.
