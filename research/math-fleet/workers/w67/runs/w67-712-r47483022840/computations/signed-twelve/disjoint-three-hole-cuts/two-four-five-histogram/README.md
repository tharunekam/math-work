# Minimum indegree and the two-two, three-four, seven-five histogram

In every twelve-point E127/H3 template with three disjoint holes, every vertex has indegree at least four. This excludes the outgoing-degree histogram [0,0,2,0,3,7].

The signed pair-codegree bound six and the maximum outgoing row size five are established in packet tree 8716f58e42b84f5b24dbe5f7b17433af47b0425e at W67 commit 4bec87ce19ad3ab9a4a188b0db378e68911c4e8b. The nine hole-supported vertices have incident fork count 22, and the three hole-isolated vertices have incident fork count 24.

## Every vertex has indegree at least four

Suppose a vertex v had indegree at most three. At a blank pair vx, all incident forks must be centred at common predecessors of v and x. Their number is at most the indegree of v, hence at most three.

A pair outside a common hole requires at least four forks. Indeed, among its ten containing triples there are no holes, and at most six are ordinary. Therefore each blank neighbor of v must lie in the same hole as v. The three holes are disjoint, so at most two such neighbors exist.

On the other hand, the outgoing degree of v is at most five and its indegree at most three. At least 11-5-3=3 incident pairs are blank. This contradiction proves the minimum indegree bound for the actual template.

## Exclusion of the histogram

Assume there are two outgoing rows of size two, three of size four and seven of size five. Call these vertex sets T, Q and P respectively. For any vertex v, let t, q and p be the respective incoming counts from these classes. Its incident fork count is
choose(d(v),2) + t + 3q + 4p.

At a supported P vertex, t+3q+4p=12. If t=0, the bounds 0<=q<=3 force q=0 and p=3. This violates indegree at least four. Every supported P vertex therefore receives at least one arc from T.

There are seven P vertices and only three isolated vertices in the entire template. Hence at least four P vertices are supported. The two T rows supply exactly four outgoing arcs in total. It follows that exactly four P vertices are supported, each receives exactly one T arc, and all T arcs go to those four vertices. All three isolated vertices belong to P. Both T vertices and all Q vertices are supported.

At a supported P vertex, t=1 gives 3q+4p=11, forcing q=1 and p=2. At an isolated P vertex, t=0 gives 3q+4p=14, forcing q=2 and p=2.

At either supported T vertex, t=0 and choose(2,2)=1 give 3q+4p=21. This forces q=3 and p=3.

The required number of Q arcs into the P and T classes is therefore
4*1 + 3*2 + 2*3 = 16.
The three Q rows supply only 3*4=12 arcs in total. This contradiction excludes the histogram.

## Replay

verify.js checks the 24 small-indegree degree pairs, enumerates all weighted incoming possibilities within the class-size bounds, and checks the final sixteen-versus-twelve arc count. Its full output is in receipt.json.

The argument was independently reviewed by the checks agent. The finite arithmetic replay completed in JavaScript V8. Lean formalization is pending.
