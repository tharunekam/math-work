"""Verify the complete periodic fractions used as examples in PERIOD_GROWTH.md."""
from fractions import Fraction

def fraction_data(d):
    r = 1
    digits = []
    while True:
        a,r = divmod(10*r,d)
        digits.append(a)
        if r == 1:
            break
    diffs = [abs(a-digits[i-1]) for i,a in enumerate(digits)]
    w = len(digits)
    u = next(k for k in range(1,w+1) if all(x == diffs[(j+k)%w] for j,x in enumerate(diffs)))
    word = int(''.join(map(str,diffs)))
    return w,u,Fraction(word,10**w-1).denominator

if __name__ == '__main__':
    expected = {7:(6,3,999), 17:(16,8,(10**8-1)//9),
                97:(96,48,(10**48-1)//33), 487:(486,243,10**243-1)}
    for d,axes in expected.items():
        result = fraction_data(d)
        assert result == axes, (d,result,axes)
        print(d,*result)
