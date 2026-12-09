# [batch] Erdős 19: separate six large lines from the remaining full-support colorings

For the registered finite-thirteen obstruction with full support, the certified reduction splits the positive cardinality range at six. The first child asks for a proper coloring by thirteen colors when exactly six large lines are present. The second child retains the original obstruction and the range from seven to eleven large lines. The proof reconstructs the exact registered parent by case analysis on that cardinality.

The clean submission fork is `6057fbb9ecf0e706836d2b735eac70c7c361100b`, with a single new file based on `55f5d163be18107c4473a4d5dcba3cb6179c567a`. The original checker accepted the identical source blob `4ba24d7b62ebe1187827af578fdc9c3e1ab7c7c4` on tested fork commit `a522ff42a4c551a5a84be3eccc67b3a73285dc6e`. Its verdict recorded exit 0, no warnings, no errors and only `propext`, `Classical.choice`, `Quot.sound`. This submission contains the reduction alone. The companion proof is undergoing its separate checker run.

[Original canonical checker and full uploaded receipt](https://github.com/tharunekam/math-work/actions/runs/48188881113/job/147911151848)
