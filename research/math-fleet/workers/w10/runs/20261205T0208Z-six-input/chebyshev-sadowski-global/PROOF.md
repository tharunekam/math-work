# All Chebyshev powers on Sadowski's positive five-input family

For every positive integer parameter on Sadowski's published family, every choice of the five published positive input anchors and every positive degree m, the directed Chebyshev construction in the previous packet fails to give a positive integral square input. The proof for the four anchors greater than t, and for coefficient orientations placing a smaller coefficient in the distinguished position, is the denominator and interval argument in chebyshev-sadowski/README.md. Here we settle x=t without any upper bound on m or t. In this case the candidate fails even the rational-square test.

Write b=12t+7, c=1+b(t+1), q=2t+1, Y=T_m(q), U=U_{m−1}(q). Both Y and U are integers and nonzero for q>1. The identity Y²−1=(q²−1)U²=4t(t+1)U² gives Y²≡1 modulo both t and t+1. For X=[(b−1)Y²−b]/b and B=c(b−1)Y²−b²(t+1), direct multiplication gives

    F(c,X)=[2(b−1)YU/b]² · t(t+1)B.

If this is a rational square, the integer t(t+1)B must be an integer square. Modulo t we have B≡8·6−7²=−1, so every prime dividing t has even valuation in t. Modulo t+1 we have B≡−6, so every prime dividing t+1 outside {2,3} has even valuation there. These reductions use gcd(t,t+1)=1.

Thus t=w². The integer w²+1 is never divisible by 3, and for w≥1 it lies strictly between w² and (w+1)². Hence t+1=2v². Squares modulo seven are {0,1,2,4}; requiring t to be a square and t+1 to be twice a square leaves only t≡0 or 1. The defining Pell condition s²=33t²+46t+17 then gives s²≡3 or 5 mod 7, impossible.

The original m≤24 full-divisor tests are preserved as a separate finite check. This theorem eliminates a construction for this marked five-input family; it makes no assertion about additional inputs of a different form.

## Reusable obstruction at any universal mark

For arbitrary positive integer a<b, x>0, set c=a+b+abx, so x is the universal linear mark (c−a−b)/(ab) and q=2ax+1. For Y=T_m(q), U=U_{m−1}(q) put

    X=[(b−a)Y²−b]/(ab),
    W=−a(1+bx)+4x(ax+1)c(b−a)U².

Then F(c,X)=[2(b−a)YU/b]² x(ax+1)W. Indeed c(b−a)Y²−b²(ax+1)=aW, using Y²=1+4ax(ax+1)U². Since W≡−a modulo x and W≡b−a modulo ax+1, squarehood requires the squarefree part of x to divide a and the squarefree part of ax+1 to divide b−a. In particular every directed Chebyshev power at a universal mark on an a=1 model requires x itself to be square. These are necessary conditions, not sufficient ones.
