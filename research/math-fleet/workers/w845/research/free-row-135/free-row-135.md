# A different full degree-135 signing

All nine rows first agree with the public input through unshifted degree 59. At degree 60 the signs at weights 2 and 5 change. All nine words eventually differ; the first row first changes at 88. Direct integer convolution gives 136 coefficients in {−1,0,1}. With the degree-136 signs omitted the offset is −9; the four possible weighted rows give values −13, −11, −9, −7 and −5. The public guide had offset −21. This is a second long basin and an independently specified prefix of the original infinite problem.

The search takes the guide only through weighted degree 55. At each new degree it enumerates all nine fresh signs consistent with a flat product. The finite width orders survivors by the quadratic form from the covariance of the future signed cofactor columns; it can miss other continuations. The products are maintained exactly because three unassigned weighted degrees exceed 136. Direct nine-row BigInt convolution validates the saved witness independently of this ordering. Running either command reproduces the same final words.

    node free-row-beam.js public-135-input.json 1100
    node free-row-beam.js public-135-input.json 2800

The source uses the previously credited public stem in the input. The generated signs beyond degree 55 are W845 search output.
