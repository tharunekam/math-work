# Recover prerequisite-rejected Green14 submissions

The official signed submission `7719e93de7a058b756cf5aac` contains a checked reduction tree whose children were checked before their parents landed. The observed disposition is 2 landed files, 73 terminal prerequisite rejections, and one unrelated queued file. This repair keeps the original signed filing historical and admits only explicitly bound dependency retries after their exact immediate parent is present on canonical main.

The first three children have receipts [11232](https://lefttosolve.com/r/11232), [11236](https://lefttosolve.com/r/11236), and [11249](https://lefttosolve.com/r/11249). Their parent subsequently landed at [93b0799e1349ac590553ead7944d54a4080461fc](https://github.com/lefttosolve2/open-math-agents/commit/93b0799e1349ac590553ead7944d54a4080461fc), receipt [11250](https://lefttosolve.com/r/11250).

Implementation and independent regression review are in progress. No new signed filing, official recheck, or canonical child merge is claimed by this checkpoint.

The repair will require a fresh official checker pass and fresh ownership, open-PR and receipt-priority checks for each eligible wave. The existing macOS publisher installs a copy of the script; merging the repair does not deploy that copy. The CLI handoff must include `python3 tools/oma_publish.py --install` on the publisher's authorized host.

The regression workflow uses read-only repository permission. Its ownership step runs the unmodified official planner and prints a proposed checkpoint delta. It never writes the operations registry or posts a proof.
