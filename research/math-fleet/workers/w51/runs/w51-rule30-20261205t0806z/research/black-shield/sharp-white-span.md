# Bounding a center period by its number of white phases

Suppose the singleton Rule 30 center has an eventual period P containing k white phases. Start G(0)=0 and use

    j = floor(G(k)/4)+1
    G(k+1) = G(k)+7j−floor(j/5)+2.

Then P≤G(k). The first positive bounds are 9, 32, 96, 268, 733 and 1,987. This recursion is strictly smaller than the sponsor's earlier seven-tick recursion for every k≥3. An explicit bound valid at all k is 10^k(17P+96) ≤ 96·27^k. The period need not be primitive and the white phases need not be evenly spaced. Separate finite strip computations can impose lower upper bounds at particular small k.

The prior backward scan is due to Rule30SparseWhitePeriods. Its masked Jen step finds a white phase v where the eastern neighbor disagrees between successive periods. If another white phase lies d ticks before v, the preceding run cannot meet the readiness threshold for j=floor(d/4)+1 pairs. Otherwise the two eastern observations would agree through v. The new recurrence uses the checked 262,144-word shield at every such step. If the bound depends only on these gap inequalities, its value is attained at every k by choosing each gap one below the readiness threshold. This numerical sharpness concerns abstract cyclic gaps. The argument supplies no physical periodic example. [Sponsor scan and prior recursion](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7523eff8b196afe2895f45ec5182b4565d6db7f0/lean/Ruliology/CellularAutomata/Rule30SparseWhitePeriods.lean) · [Original shield receipt](../../verification/47601360244/complete.json)

The worker extracted the common scan so that both the existing extremal-cost theorem and this concrete specialization use the same proof. All earlier public extremal declarations retain their signatures. The new general result and its closed geometric bound await their stock Lean receipts. Independent checks compared both recursions through 250 whites and tested 1,507,327 pairs of white phases in all 32,752 non-all-black words of lengths up to 14. [Replay data](sharp-white-span.json)
