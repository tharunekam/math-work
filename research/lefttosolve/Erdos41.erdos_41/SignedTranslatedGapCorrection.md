# The exact correction for a signed palette of full-gap windows

Let $A\subseteq\mathbb N$ be an ordinary $B_3$ set, $D=(A-A)\cap\mathbb N_{>0}$, $T\subseteq A$ a finite family of anchors, and $P\subseteq\mathbb Z$ any finite set. Count $S=\#\{(a,d)\in T\times D:d-a\in P\}$. Put
$$
 C=\sum_{u\in A,\,-u\in P}\#\{a\in T:u<a\}.
$$
Then
$$
 0\le S-C\le2\,|P\setminus(-A)|.
$$
Every term of $C$ is present. This includes the reflected site zero whenever $0\in A$.

Write an occurring positive gap $d=h-v$ using its unique ordered endpoints. The signed label is $t=h-v-a$. If $t=-u$ with $u\in A$, then $h+u=a+v$. Two-sum uniqueness forces $h=a$ and $u=v$, since $h>v$. Conversely each old pair $u<a$ gives exactly that incidence. On the remaining labels, $h\ne a,v$. An equality of labels determines $h$ and the unordered low pair $\{a,v\}$ by three-sum uniqueness. Each label contributes one incidence when the lows coincide and at most two otherwise. The Lean theorems **SignedForwardGapFibres.native**, **proper** and **corrected** prove the classification and bound for any list of distinct witnessed incidences and any finite signed palette. Their kernel receipt accompanies the full Mathlib nonnegative translated ledger.

For $P=(q,q+R]\cap\mathbb Z$, define the residual at the individual site
$$
 E_q(a)=\#\bigl(D\cap(a+q,a+q+R]\bigr)-
 \#\{u\in A:u<a,\,-u\in P\}.
$$
It is nonnegative. The estimate gives $\sum_{a\in T} E_q(a)\le2(R-|P\cap(-A)|)\le2R$ for every integer $q$. Therefore all three conclusions in **UniformTranslatedGapMixtures.md** apply to the residual for mixtures of signed translations, with the same physical window and the same bounds. This extends the expected old-site pattern from **OldGapTranslationLimits.md** to moving signed palettes with a cardinality budget independent of their position.

The factor two remains simultaneously attainable for every finite signed palette if it is disjoint from the reflected sites. For a given palette choose $c\ge0$ with $c+\min P>0$, and apply the finite construction in **SharpTranslatedIncidenceWindows.md** to the distinct positive labels $t+c$, $t\in P$. Translating all resulting sites upwards by $c$ preserves $B_3$, preserves their positive differences, and subtracts $c$ from every signed label. All sites are at least $c$, so the prescribed palette is disjoint from the reflected row. For the empty palette the statement is immediate.
