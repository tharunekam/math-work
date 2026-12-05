# Extending a nine-site model to ten sites

A ten-site configuration with at most four distances would give a nine-site configuration after deleting any point. For the four retained nine-site models, the sums of squares of the four colour multiplicities are 378, 324, 432 and 402. This statistic is invariant under a permutation of the colours.

Fix one of the models on the first nine points. Let $a_c$ count edges of colour $c$ incident with the tenth point. The four nonnegative counts sum to nine, so there are exactly 220 possibilities for them. If the new edge at old vertex $i$ has colour $r$, deleting $i$ gives colour $c$ multiplicity $M_c+a_c-d_{ic}-[r=c]$, where $M_c$ and $d_{ic}$ are the model multiplicity and vertex degree. Hence $a_r$ must be positive and the sum of the squares of these four new multiplicities must be one of the four displayed values.

Of the 880 choices of model and count vector, 871 leave some old vertex with no possible colour. In each of the other nine, more old vertices are forced to use a colour than the count vector allows. The numbers of these latter cases per model are 0, 4, 5 and 0. This uses no assumptions about the distances except the four-model deletion classification. A separate direct check of all 1,048,576 assignments of colours to the nine new edges also leaves zero possibilities.

The kernel certificate `TenDeletionBudget.lean` tests the 880 count vectors. Its geometric application needs the nine-site classification and the transport of the model's degree and multiplicity data.
