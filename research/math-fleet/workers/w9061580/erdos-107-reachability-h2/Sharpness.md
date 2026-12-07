# A matching fifteen-label witness

The sixteen-label finite obstruction is sharp for the constraints used in the reachability proof. The file `check-sharp-15.mjs` includes a complete 455-bit table in lexicographic triple order. It checks every four-label packet directly and enumerates every ordered subset of three to six labels. The fixed packet on labels 6, 7, 8, 9 is positive, positive, negative, negative (zero-based indices). Among increasing chains there are 79 positive and 157 negative chains of length four, 13 negative chains of length five, and no positive chains of length five or negative chains of length six. No positive and negative four-chains share both endpoints. No positive triple has the endpoints of a negative five-chain.

Run `node check-sharp-15.mjs` from this directory. This witness concerns the finite sign-table constraints at fifteen labels. The requested native theorem asks for reachability of a pair and uses the jump to sixteen labels.
