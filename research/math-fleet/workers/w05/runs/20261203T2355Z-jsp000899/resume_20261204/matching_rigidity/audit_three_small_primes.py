"""Independent F_q[i] checks for the regular triangle, pentagon and heptagon."""
from audit_full_prime_polygons import check

if __name__=='__main__':
    for n,q in ((3,20011),(5,20011),(7,20063)):
        answer=check(n,q)
        assert answer is not None
        print('n',n,'q',q,'order-n root, radii, enlarged histogram',answer)
