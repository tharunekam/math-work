# Why changing pairings does not separate four maximal pentagon product codes

Write a pentagon edge as {u,u+1} in the residue field modulo five. On a matched pair of coordinates, the maximal independent code of checksum z contains (x,2x+z) for every x. For edge starts u,v, its product box is empty exactly when v=z+2u−2, or equivalently u=3(v+2−z). Thus, after choosing either endpoint's edge, exactly one edge start is prohibited at the other endpoint.

Consider at most four proposed inner code types, with arbitrary different pairings of the coordinates and arbitrary checksums in each type. Assign edge starts to the coordinates in any order. For every previously assigned neighbor of the current coordinate, its matching supplies one prohibited start. There is at most one such neighbor per type, and there are five starts, so an allowable start always remains. At the end, each matching constraint of each type is locally feasible. The pairs inside each type are disjoint, so the local witnesses assemble into a codeword of that type in the single constructed output box.

Consequently no four such types can guarantee exclusion of one whole type from every box by changing the pairings or by shifting their checksums. The five parallel checksum classes used by the list-four construction do guarantee this exclusion. This is a bound on this method of separating entire types. If types overlap, different types' witnesses can coincide, and the argument has no conclusion that a given box has four distinct words.

`RamseyPaleyPairedBarrier.lean` encodes the five-residue equivalences and the greedy simultaneous choice, with strict kernel verification pending. This argument does not resolve capacities at fixed list sizes two or three.
