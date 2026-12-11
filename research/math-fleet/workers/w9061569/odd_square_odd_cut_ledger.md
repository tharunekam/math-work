# High-zero-row odd-cut ledger and the stronger odd edge connectivity

W9061569 G23; continuation of the actual saturated odd-square label geometry. W103's rounded-cut attribution is retained. This is a graph-level obstruction without defect rank or nonsquare restrictions, not a root proof.

Let D=2a+1>=5 and assume the inherited high-mean saturated odd-square graph. Keep H,M,C, T={v:(A1_H)_v=a+1}, U=V\T, X,Y,R, and Rg,Yg. Write t_H=|T intersect H|, t_M=|T intersect M|, t_C=|T intersect C|. We have h=|H|=a(2a+1), m=2a+2, |C|=h-1, |T|=h, and the high-to-low X row and column sums equal a or a+1 according to U/T. Counting X entries gives t_C=t_H+a, and so
    2t_H+t_M=2a^2.

## 1. New hollow parity condition

The induced original high graph is hollow and its vertex degrees are a on U intersect H and a+1 on T intersect H. By handshaking,
    a h+t_H = 2a^2(a+1)-t_M/2
is even. Hence
    t_M is divisible by 4.
The original middle graph is hollow, with each U middle vertex of degree two inside M and each T middle vertex of degree zero. Thus on U intersect M it is 2-regular and C4-free. It cannot have exactly two vertices (simple degree two is impossible) or exactly four vertices (the only simple 2-regular graph on four vertices is C4). Together with t_M divisible by four this gives:
    a even: |U intersect M|>=6, hence t_M<=2a-4;
    a odd: |U intersect M|=0 or >=8.
These are additional actual graph constraints not valid for arbitrary looped completion controls.

## 2. Exact odd-cut adjacency ledger

For a low vertex u, let d_u=deg_H(u)-a in {0,1}. Let q_u count original high neighbors in U (nonzero Y rows), j_u original non-high neighbors in U, and b_u original non-high neighbors in T. By the inherited exact U-neighbor count and total original degree 2a on C,
    q_u+j_u=a,
    j_u+b_u=a-d_u.
The number of original high neighbors in T (zero Y rows) is therefore exactly
    p_u=a+d_u-q_u=a-b_u <= a.
This sharper high-zero-row capacity is independent of the actual X column sum a or a+1.

Take any odd-cardinality set B of middle labels, with crossing R low set V and e=|V|. Every high row in T (zero Y) selects a matching covering all labels, so its number of crossing R edges is positive odd. Write that count as 1+2k_h with k_h>=0 and put K=sum_{h in T intersect H} k_h. Counting original incidences from crossing lows to high zero rows in two ways gives
    sum_{u in V} p_u = t_H+2K.
Substitution gives the exact odd-cut adjacency ledger
    a e - t_H = sum_{u in V} b_u + 2K.                    (O)
In particular a e >= t_H=a^2-t_M/2, and since t_M is divisible by four and e is odd, the total non-high T incidence sum is even. This retains an actual original neighbor count, not merely a matching cut cardinality.

## 3. Stronger odd-cut lower bound

When a is even, t_M<=2a-4 gives t_H>=a^2-a+2. Then a e>=t_H excludes e<=a-1, and e is odd (regular odd degree, odd cut size). Thus
    e>=a+1      (a even, D=1 mod 4).
When a is odd, t_M<=2a+2 gives t_H>=a^2-a-1; since a>=3, this excludes e<=a-2. Thus
    e>=a        (a odd, D=3 mod 4).
The first improves the prior lower bound a-1 by two, for every odd cut. It also excludes all possible odd cuts of size a-1 without defect rank conditions. For D=5 it gives the full regular degree 3 lower bound on odd cuts.

At the remaining smallest odd cut e=a for odd a, the entire adjacency budget in (O) becomes
    sum_{u in V} b_u+2K=t_M/2.
If t_M=0, every high zero row selects exactly one crossing edge, every crossing low vertex has all of its original non-high neighbors in U, and q_u=d_u. Thus all crossing U low vertices have zero high neighbors in U, while crossing T low vertices have exactly one. This is an additional exact rigidity statement, not an exclusion of that remaining cut.

## Scope

The new parity theorem and odd-cut ledger are independent of the signed completion defect and apply to actual high-mean saturated odd-square graphs. They improve the even-a odd edge connectivity bound and restrict the odd-a boundary. They do not eliminate arbitrary well-connected Rg, non-saturated or lower-average graph profiles, or unrestricted regular minimum-degree witnesses, and do not prove the canonical Ramsey theorem.
