"""Check an attained positive branch and a borrowed branch at two plateau lengths."""
from fractions import Fraction
import json

def differences(word):
    return int("".join(str(abs(int(a)-int(b))) for a,b in zip(word, word[1:])) or "0")

def branch_value(word):
    return 9 * (8*int(word) + 1) - 8*int(word[0])*10**len(word)

checks = {"sharp_exponent": 0, "borrowed_branch": 0}
for k in range(1, 51):
    x = 10**k
    n = 2*(x-1)//3
    word = "2"*k + "1"*k
    assert int(word) == n*(n+1)//2
    assert differences(word) == x//10
    assert branch_value(word) == 1-8*x
    assert 9*(8*int(word)+1) == (1-4*x)**2
    checks["sharp_exponent"] += 1
for k in range(4,51,2):
    x = 10**k
    expected = (x-8)*(x-7)//2
    base = "4" + "09"*(k//2-1) + "02" + "7"*(k-2) + "91"
    for extra in (0,k+3):
        word = "4"*extra + base
        assert differences(word) == expected
        assert branch_value(word) == 961 - Fraction(5000*x + 280*x*x, 11)
        checks["borrowed_branch"] += 1
print(json.dumps(checks, indent=2))
