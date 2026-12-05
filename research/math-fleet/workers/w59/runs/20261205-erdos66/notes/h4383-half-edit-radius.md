# Two changes outside the nine half coordinates do not suffice

Round the nine half coordinates of the [archived point](h4383-half-integral.md) arbitrarily. Every Boolean set in the registered finite envelope through row 4382 must additionally change at least three originally integral coordinates of this point. The additional edits may occur anywhere from 0 through 4382. Coordinates above 4382 cannot affect the rows. This bound concerns this particular fractional point.

There are 512 binary roundings and 4,374 remaining coordinates. The check covers exactly $512(1+4374+\binom{4374}{2})=4,898,880,512$ distinct sets. The unique rounding that minimizes the number of violated rows has mask 53 in ascending half-coordinate order, with the least significant bit first. Its two violating rows are 4115 and 4382.

For a rounded set with indicator $b$, toggling $x$ changes row $n$ by $d_x(n)=2s_x b(n-x)+[2x=n]$, with $s_x=1-2b(x)$ and the indicator extended by zero on negative inputs. For two distinct toggles add $d_x(n)+d_y(n)+2s_xs_y[x+y=n]$. This follows by expanding the ordered convolution exactly, including both edge orientations and the diagonal.

The replay enumerates every rounding and first toggle. For each initially violated row, it partitions the possible second coordinates by their exact single-toggle change, intersects the admissible masks, and handles the cross term at the one possible coordinate $y=n-x$. A sentinel includes the one-toggle case. The resulting 10,487 candidates pass all initially violated rows. A direct test of every prescribed row rejects all of them. A separate run enumerated repairing partners in one violated row after the first flip and reached the same result. On 64 smaller instances the mask algorithm reproduced brute-force enumeration of the complete solution sets over 35,380 assignments.

From the search directory:

~~~sh
node verify_half_edit_radius.mjs intermediate/horizon-4382.json relaxations/horizon-4383-half-integral.json
~~~
