# Exact lower bounds at all higher-support budgets

Using the forty new public-table pair factors and the separately certified 226-digit root, evaluate every higher-support budget from 0 through 42 at the same 32,768 pair vertices per tuple. One fixed free-coordinate set per tuple covers every compatible singleton orientation. Both the signed matching expansion and the independent vertex-deletion/budget recurrence give exactly the same 43 integers in each row.

All 28 even six-spoke tuples have a positive survivor bound at 27 higher-support groups. All 28 odd tuples have a positive bound at 28 groups. The smallest established fractions at those thresholds are 20,597,318,898/707,453,662,440 and 16,738,151,661/731,531,927,875, respectively, for U=(7,11,13,17,19,23). At the next levels 27/28 even and 25/28 odd are positive in this census. The four unresolved tuple/budget pairs can be read directly from the committed rows. Other choices of free coordinates or tighter incidence bounds could improve their lower estimates.

The 36,057 orientations and all 1,835,008 endpoint evaluations per method are accounted for in the JSON receipt. Run `node replay-all-budgets.js` from this folder or any directory using the file's full path. These are conditional six-spoke covering exclusions. They do not supply a pointwise prime witness for every n.
