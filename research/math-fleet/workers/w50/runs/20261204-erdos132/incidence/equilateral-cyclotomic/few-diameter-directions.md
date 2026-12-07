# Bounding the number of diameter directions before assuming rational site angles

Take a finite equal-length rotation group and a hypothetical configuration of at least five sites with a single rare distance. Once a diameter triangle is ruled out, disjoint-diameters.md shows that all diameter segments share a midpoint and their antipodal endpoints lie on a common circle. Translate the midpoint to zero, scale this circle to radius one, and rotate the first antipodal pair to ±1. Every antipodal endpoint t is a root of unity, because its oriented diameter vector 2t differs from the first by an actual equal-length rotation.

Fix any other site z with z≠0 and |z|≠1. For every such t, normalization of the diameter ±t gives a cyclotomic unit ratio (z+t)/(z−t). Its quotient by its complex conjugate, denoted y, is a root of unity. With r=|z|²−1, points (t,y) solve
\[
  (r+z/t-\bar z t)y=r-z/t+\bar z t .
\]
Both r and z are nonzero. The two Laurent coefficients have no common zero in the multiplicative group: their sum is 2r. Clearing t gives coprime coefficients and the linear polynomial in y is irreducible in the Laurent polynomial ring. Its rational graph function has finite nonzero value −1 at both 0 and infinity, so if it were a monomial it would be a constant. It is not constant when rz≠0. Thus the curve is not a one-dimensional torsion translate. Its Newton polygon is the rectangle [−1,1]×[0,1] of area 2. The main result of F. Beukers and C. J. Smyth, “Cyclotomic points on curves”, §4.1, yields at most 44 torsion points. See https://www.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf.

Each of M distinct diameters supplies both ±t as distinct first coordinates. Hence M≤22 if there is any such z. If M≥23, every site already belongs to the diameter circle or its center; the known circle/center result yields two rare distances at size at least five. This bound uses the unit ratio across each pair of diameter endpoints; it does not require all individual doubled site directions to be roots of unity.
