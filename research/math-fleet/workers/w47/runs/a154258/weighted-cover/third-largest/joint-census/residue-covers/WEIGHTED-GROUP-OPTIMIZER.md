# Weighted certificates for fixed residue assignments

Each row is a distinct admissible Fibonacci shift. A column for an explicit prime partitions its rows by the shift residue. A covering assignment chooses one cell in each column plus at most the recorded number of arbitrary rows for unresolved prime factors. First fix and remove some small-prime cells. Every other assignment then lives on the surviving rows.

Give every surviving row a positive integer weight. Split the explicit columns into consecutive groups of one, two or three. In each group evaluate the weight of the union for every possible choice of one residue in each column. Sum the group's greatest possible weight over all groups and add the sum of the largest wildcard-many row weights. A strict shortfall against total row weight certifies that no assignment in the fixed sector covers all rows. Two- and three-way inclusion-exclusion computes the exact group maximum. Any column whose largest cell contains at most four rows can instead be charged to the wildcard budget.

The search uses multiplicative updates with smoothed maximizing labels, including the wildcard constraint. It rounds the resulting real row weights to integers before testing a candidate. Every acceptance follows solely from the resulting integer inequality. The deterministic self-test compares the group-capacity computation to independent direct row-by-row enumeration on 400 small matrix instances.

The complete argument for a conductor requires all residues of each fixed small prime to be visited and all wildcards and all explicit primes to come from the prior verified primitive-factor / separated-sample certificate. A single successful branch by itself is insufficient.

For a leaf, the integer shortfall divided by its greatest row weight and rounded upwards gives a lower bound on the number of distinct surviving shifts. The receipt records that bound together with the numbers of wildcard places, surviving input rows and explicit columns.
