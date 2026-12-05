# Nine unrestricted four-input fibers

Each row gives all positive integer inputs to the indicated cubic. The five Sadowski parameters belong to the non-Pell part of the parameter line. The Dujella rows include two sporadic specializations and the first two positive four-mark Pell specializations.

| Family | Parameter | Coefficients | Square classes | Orbit pairs | All positive inputs |
|---|---:|---|---:|---:|---|
| Sadowski | 7 | 1, 91, 729 | 14 | 677 | 7, 29, 447, 59492231 |
| Sadowski | 33 | 1, 403, 13703 | 14 | 1,254 | 33, 133, 1053, 99140328033 |
| Sadowski | 44 | 1, 535, 24076 | 4 | 1,354 | 44, 177, 34224, 408068168804 |
| Sadowski | 45 | 1, 547, 25163 | 8 | 366 | 45, 181, 206765, 455878473645 |
| Sadowski | 808 | 1, 9703, 7849728 | 16 | 6,702 | 808, 3233, 38808, 796600422610219808 |
| Dujella | 2 | 2, 7, 121 | 8 | 237 | 2, 8, 17, 1562 |
| Dujella | 22 | 22, 67, 11881 | 16 | 1,431 | 2, 8, 362, 143642 |
| Dujella | 28 | 28, 85, 19153 | 8 | 1,734 | 2, 3, 8, 231194 |
| Dujella | 160 | 160, 481, 616321 | 8 | 2,970 | 2, 3, 8, 7403546 |

The orbit certificates use the effective bound and its two independent interval-logarithm replays in CompleteThreeFibers.md. For every square-class triple, the program permutes the coefficients so that the chosen two fields have short fundamental-unit periods. This is valid with any positive common coefficient $a$. Put $b<c$ for the other two, let $H_1=2abx+a+b$, $H_2=2acx+a+c$ and set $k_1=|b-a|$, $k_2=|c-a|$. Then

$$cH_1-bH_2=a(c-b)>0,$$
$$c^2(H_1^2-k_1^2)-b^2(H_2^2-k_2^2)=4abc(c-b)(1+ax)>0.$$

For $Z_i=H_i+\sqrt{H_i^2-k_i^2}$ this proves $cZ_1>bZ_2$. At positive integer $x$, $bH_2>a(c-b)$, so $cH_1<2bH_2$ and $cZ_1<4bZ_2$. Also $2H_i-Z_i\le k_i$, hence $cZ_1-bZ_2<2a(c-b)+bk_2$. These bounds give the required positive linear form in each permuted system. Every sign-sensitive difference used as a norm bound is absolute.

The source enumerates all squarefree multiplier choices from the prime factors of the coefficient differences, checks the necessary quadratic characters at prime divisors of the coefficients, then filters simultaneous residue classes and proves every surviving pair intersection. The nine rows use 16,725 orbit pairs. For the additional Sadowski parameter 45, the mark 206765 first appeared in a complete scan of $1\le t\le30000$, $65537\le x\le327680$, comprising 7,864,320,000 pairs. The unbounded classification also checks its much larger input 455878473645.

Run node nine-unrestricted-fibers.mjs in this directory. Every mark is emitted as a decimal string to preserve integer precision.
