# Degree 135 after a weight-three and weight-nine factor exchange

These two actual nine-row signings agree with the public guide only through weighted degree 8. Write t=X³ and G₊(u)=1+u+u²+u³+u⁴, G₋(u)=1−u+u²−u³+u⁴. Truncating each raw factor at weighted degree 42 gives the public pair (1−t+t²)G₊(t³) and G₋(t³) at weights 3 and 9. Exchange G₊ and G₋. All new coefficient signs are legal, and the entire finite pair product is identical through its full degree 78. The changed weighted positions are 9,12,15,27,30,33 in row 3 and 9,27 in row 9. The prescribed four subsequent degrees of the seed are in the receipt.

Starting at this degree-46 seed, a joint search released every raw sign and every output coefficient. Two beam widths gave different integer-valid degree-135 words. Independent BigInt convolution verifies all 136 coefficients of each word. Their degree-136 offsets before choosing the four new signs are −35 and −29. These numerical values exclude a one-step extension of the two particular words. The nonlinear search is heuristic and the first logical statement is the existence of the two explicit prefixes.

    node verify-cofactor-switch.js odd-switch-135.json public-135-input.json
    node verify-cofactor-switch.js odd-switch-135.json public-135-input.json --search

The source input preserves the attribution of the existing public search. The factor redistribution and all subsequent signs were calculated for W845.
