# Exhausting a three-host embedding of sample 227

Fix the three placements on orbits 0, 14 and 11 recorded in sample-227-depth-3.json. Their partial line assignment prescribes 139 directions and gives 972 closed 27-point plane cosets. It cannot extend to a translation geometry in the proposed 2,187-point class.

Any extension must place a compatible vector host for every still-unassigned long orbit. Enumerating the eligible hosts for orbit 5 gives 2,056 signed choices. Of those, 2,034 already force a triangle to exceed 27 points, 16 fail the consistency tests for translated plane components, and three fail the forced vector-host test. The other three choices all fail at the next orbit. The full list, including the 2,053 earlier outcomes and the three specific surviving host assignments, is in sample-227-orbit-5-complete.json. This first-level list uses the C++ closure and host tests.

| Choice on orbit 5 | Next orbit | Signed placements | Independently replayed 28-point witnesses |
|---|---|---|---|
| First | 30 | 992 | 992 |
| Second | 30 | 992 | 992 |
| Third | 30 | 1,032 | 1,032 |

At the second level each contradiction uses 25 prescribed joins starting with three points. All 3,016 contradictions replay in standard-library Python. The verifier reconstructs the rooted one-factorization, prescribed lines and compatible hosts and checks the distinct points. Receipts are sample-227-depth-5-audit.json, sample-227-choice-2-audit.json and sample-227-choice-3-audit.json.

Reproduce the first enumeration with the following command from the constructions directory.

```sh
python screen-one-bose-orbit.py --sample 227 --hosts sample-227-depth-3.json --output orbit-5-replay.json
```

The scope is the specific three-host embedding. Other host assignments for the same 27-point local plane, including other orbit-11 choices extending the two-host prefix, are still possible.
