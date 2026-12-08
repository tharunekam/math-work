# Unique opposite pairing in a four-hue diameter bank

Let two distinct diameter segments have common squared length L in the Euclidean plane. Write a,b,c,d for the squared distances across their endpoints in a 2×2 matrix in row order. Each lies between zero and L. If four distinct values occur, a second diameter pair realizing the same palette must use the same partition into opposite positions {{a,d},{b,c}}. Thus in a fully distinguished F4-labelled bank the sum p+q of the two independent projected direction increments is fixed across all saturated pairs.

For the doubled Gram determinant of the endpoints in order (first pair, second pair), put
```
G(L,a,b,c,d) = gramPolynomial L a b c d L .
```
It vanishes by the two-dimensional Gram rank. Let S=a+b+c+d and H=a+d−b−c. Swapping a and b changes H to H'=b+d−a−c. Direct expansion gives
```
2[G(L,a,b,c,d)−G(L,b,a,c,d)] = (3L−S)(H²−H'²).
```
Relabeling or transposing the two rows and two columns yields all three choices of opposite-pair partition. The corresponding three signed sums have pairwise different squares: each difference of squares is ±4 times a product of two differences of distinct hues.

The exceptional value S=3L cannot hold. Write x=L−a,y=L−b,z=L−c,w=L−d, so all deficits are nonnegative and L=x+y+z+w. Full expansion then gives
```
G = 6 Σ_{i ≠ j} x_i² x_j + 14 Σ_{i<j<k} x_i x_j x_k .
```
At least three deficits are strictly positive for four distinct hues, so G>0. In fact if S=3L and all physical cross squares are bounded by L, at most one deficit can be positive: either L=0 or the four squared values are 0,L,L,L. The latter has coincident endpoints. The algebra does not require assigning a sign to any unoriented diameter.
