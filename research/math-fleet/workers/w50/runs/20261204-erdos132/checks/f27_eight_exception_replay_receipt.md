# Independent replay of six exceptional F27 exact-eight-palette representatives

Parent complete computation: 958e78c376c42f9db8d69ae59d83468ed6f0cf89.
Run: python f27_eight_exception_replay.py (NetworkX 3.6.1).
Local source blob 3e642c1d96f7ed8f4028548cd066c3b6f8cedf23; SHA256 c8cc0d9850c48b066d256bef5fde2c6459056e258066ccfb7ffcb64937b8a8ab.
Complete raw stdout SHA256 3293789112d706cce822678953e69368c4bc0c42d43b80b34908bdbaa1d20d50 (order of maximal clique output may vary by library).
Uses alternate multiplication by t, the last norm-one vector as the fixed edge instead of minimum neighborhood, and NetworkX maximal clique enumeration with no size/color pruning. All six representatives complete. Every maximal clique of size >=16 has size 27 and at least three colors of maximum degree 2. Thus even the simpler degree criterion suffices for every subset of those cliques realizing all eight labels.

Form | representative | common neighbors | all maximal size histogram | large | safe labels
0 | 18851 | 71 | [(5,40),(6,144),(7,60),(8,28),(9,24),(11,22),(27,2)] | 2 | 3,4,16,21
0 | 19038 | 57 | [(5,34),(6,52),(7,44),(8,10),(9,8),(13,24),(27,1)] | 1 | 1,4,12,18
1 | 5459 | 81 | [(5,26),(6,176),(7,258),(8,106),(9,34),(10,32),(27,2)] | 2 | 3,15,20
1 | 15134 | 73 | [(5,14),(6,94),(7,144),(8,48),(9,18),(10,12),(27,2)] | 2 | 9,13,16
1 | 15898 | 75 | [(5,30),(6,364),(7,212),(8,28),(9,29),(10,8),(11,16),(12,12),(27,1)] | 1 | 1,5,9,22
1 | 17483 | 65 | [(5,10),(6,88),(7,245),(8,44),(9,81),(10,4),(13,30),(27,1)] | 1 | 1,3,12,22

The alternate anchor has nine large maximal cliques rather than six; this is consistent with transitivity on each individual norm circle, not across different norms. Both enumeration approaches close every exact-eight subset. This independent replay covers the six exceptional representatives, not a second full orbit enumeration. Ordinary/computational evidence only. No Lean gate or root submission asserted.
