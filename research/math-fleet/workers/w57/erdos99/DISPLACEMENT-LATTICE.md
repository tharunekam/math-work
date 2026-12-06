# Diameter vectors in a lattice coset

For a triangle-free global minimizer with diameter D, a connected subset of its original sites has at least D unordered diameter chords. The two orientations of those chords give distinct vectors on the circle of radius D. The site set can otherwise be arbitrary.

For D ≥ 2, divide the principal argument into bins of arc length 13. Fewer than D bins suffice, so three vectors lie in one bin. All three chord lengths are less than 13. The product of the three lengths is 2D times the absolute determinant of the two differences from a chosen vector. The determinant is positive in absolute value and strictly less than 2197/(2D).

If the vectors belong to a translate of a lattice with generators u,v, the determinant is an integer multiple of det(u,v). This gives a finite diameter bound in terms of its covolume even when the original sites are off lattice. The closed-form constants use a direct argument binning to simplify kernel verification. A gap for arbitrary diameter sets of global optimizers would require a further theorem.

The two initial modules are candidates pending the pinned exterior checker. The next step is to connect the original unordered chord count to this displacement set and discharge the lattice determinant assumption.
