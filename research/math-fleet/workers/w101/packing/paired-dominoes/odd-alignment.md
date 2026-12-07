# Odd dominoes in the two squares of side 70

Join oblongs numbered $2k-1$ and $2k$ along their common side $2k$. Dividing both coordinates by two gives a domino of dimensions $k$ and $2k$. The candidate uses all 24 scales in two squares of side 70.

Color successive columns of either square alternately $+1$ and $-1$. Its signed area is zero. Dominoes of even width contribute zero. An odd width occurs precisely for a vertical domino of odd scale $k$. Its contribution is $2k$ or $-2k$ according to its left column. Alternating the rows gives an independent signed zero sum for the horizontal dominoes of odd scale. A nonempty class of distinct positive odd labels with signed sum zero has even cardinality. Two distinct positive labels cannot have signed sum zero, so a nonempty class contains at least four labels.

Each domino has area $2k^2$. Modulo eight, an odd label contributes two and an even label contributes zero. Since $70^2=4900$ has remainder four, each square has two modulo four odd labels. The inventory contains twelve odd labels. Having just two in either square would contradict the stripe-class bound. Each square therefore has six. Two nonempty orientation classes would require at least eight, so all six odd dominoes in a square have the same orientation.

Transpose each square if necessary so its odd dominoes are horizontal. Every domino now has even width. A horizontal line through the middle of an integral grid row starts at the left wall and crosses a sequence of even widths. Every left coordinate is therefore even. Halving the horizontal coordinate gives two $35\times70$ rectangles. Each odd label is a square of side $k$. An even label $k$ is either a square of side $k$ or a rectangle of width $k/2$ and height $2k$.

The Lean file proves the cardinality consequences of the stated stripe and area constraints. The skyline solver imposes the orientation restriction in the original coordinates. It permits either orientation of an even domino at the first corner.
