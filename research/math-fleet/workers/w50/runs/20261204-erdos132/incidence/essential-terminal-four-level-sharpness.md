# The sharp fixed-level coefficients for one to four leaves

For each fixed L from 1 through 4 the star lower bound ((L+3)/2)n−O_L(n^(2/3)) in essential-terminal-many-levels.md is asymptotically attained. Use m=2s+1 axis sites (j√45,0) for −s≤j≤s. Add P=(0,√379). For t among 1,4,16,64 the respective leaves are (q_t√45,t) with q_t=0,5,11,21. Choose any L of these leaves. All n=m+L+1 sites are distinct.

For each entry, direct integer arithmetic gives 45q_t²=(t−1)(379−t). Hence every squared centre–leaf length is t·x with x=380−2√379>0 irrational. Squares within the axis–leaf lattice are integers, and each centre–axis square is 45j²+379. Thus exactly the selected L labels form the relatively irrational full dyadic class. All other squared distances generate Q. All four positive exponents are distinct, hence no marked pair can be confused with a frozen pair.

There are m−1 positive axis distances. The distances from a single off-axis site to these m axis sites depend only on |j−q| for a fixed integer q, including q=0 for the centre. They contribute at most s+|q|+1=m/2+O(1) distinct positive labels, uniformly in s. All pairs with both endpoints off the axis contribute O(1) labels. This gives R≤D≤((L+3)/2)m+O(1)=((L+3)/2)n+O(1). Together with the fixed-L star lower bound it proves sharpness of the four respective asymptotic ratios 2, 5/2, 3 and 7/2. This example is in the star case; it asserts no lower bound of 7/2 for a four-level K₂,₂ exception.

The real-coordinate source incidence/FourLevelStar.lean gives the irrational scale, both integer squared-distance formulas and each of the four marked values. The elementary finite arithmetic identity is reproduced in checks/four-level-star-values.json.
