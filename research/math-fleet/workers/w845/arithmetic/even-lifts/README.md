# Reproducible degree-132 signing

The four even-weight rows were refactored while preserving their product through degree 83. Candidate 545 admits an extension with arbitrary later signs through degree 132. Run `node search.js input131.json request132.json` in this directory. The nine row words are in ../seed132-signs.json. Index zero in every row has sign +1 and is omitted from the words.

Independent exact integer multiplication gives 31 negative, 69 zero and 33 positive coefficients among degrees 0 through 132. After multiplication by the registered factor X^9 this checks every coefficient through 141, including nine additional initial zeros. The infinite existence theorem is still open.
