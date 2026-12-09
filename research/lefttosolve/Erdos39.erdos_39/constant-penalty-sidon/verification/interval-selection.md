# Equal intervals in a prime height

Keep a most populous width-`h` interval when the high-label cap is `A = m h`. This retains at least a fraction `1/m` of that cohort for every height. In a collision the two high labels occupy the same interval and the two low labels occupy the same width-`l` interval under the cap `B = m l`. This gives

    2q ≤ (h−1)B + A(l−1),      2r ≤ h−1.

Here q and r are the original coprime block products before doubling for parity. The first inequality implies the strict bound `m q < A B`. Four intervals therefore exclude every actual collision in the first index-twelve quotient shell, where `A B = 2^(Y+2)` and `q > 2^Y`. For any fixed shell with `A B ≤ m q` the same exclusion holds with m intervals.

The independent replay checked 96,000 full rectangles at all sixteen endpoint choices, 84,864 bin assignments, and 289 dyadic first-shell examples. It tested 5,566 genuine ordered nontrivial word collisions across fifteen finite prime schedules as well as all five bin counts. The 9,916 qualifying collision tests count a collision again for each applicable bin count. Choosing one interval per height can leave collisions outside these shells. A density proof at index twelve still needs to control the unbounded remaining shells and the cost of the selected intervals.
