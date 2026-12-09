# Capture counts in the six-turn singleton case

Retain the notation of the six-turn turnover result. The shortfalls at turns 0 and 3 each place one stone, and capture \(c_0,c_3\) stones. Then

\[
c_0\ge3,\qquad c_3\ge3,\qquad c_0+c_3\ge7.
\]

Turn 4 captures every stone of \(B_0\), so its mandatory B survivor \(y\) belongs to \(B_3\setminus B_0\). It remains until B's turn 5. It is therefore in the set \(C_0\) of the next turn-0 B losses. No stone of \(C_0\) can be adjacent to \(B_0\): adjacent B stones before the turn-0 capture belong to the same group and are kept or removed together. Further, every B group of \(B_0\) has joined a strictly larger B group at turn 3. The first step of a path out of the old group in that enlarged group encounters a new B stone adjacent to \(B_0\), distinct from \(y\). Thus \(|B_3\setminus B_0|=c_0-1\ge2\). Swapping colors gives \(c_3\ge3\). [Turnover proof](SHORT-CYCLES.md)

Fix any group of \(B_0\). Of its at least four turn-0 residual liberties at most \(c_0-2\) can be B stones immediately after turn 3. The B survivor \(y\) accounts for one of the \(c_0-1\) new B stones and cannot neighbor that group. None of these old liberties is an A stone immediately after turn 3, since \(A_3\subseteq A_0\). At least \(6-c_0\) remain free. If \(c_0\le4\), this gives at least two liberties. The turn-3 component of the complement of the old enemy that contains this group must then have filled completely. All those free vertices therefore belong to the fresh capture \(C_3\). One member of \(C_3\) is an A survivor from turn 1, by the color-reversed turnover result. That member already belonged to \(A_0\) and hence cannot be one of the turn-0 residual liberties. This gives \(6-c_0\le c_3-1\). For \(c_0\ge5\), the sum bound follows from \(c_3\ge3\).
