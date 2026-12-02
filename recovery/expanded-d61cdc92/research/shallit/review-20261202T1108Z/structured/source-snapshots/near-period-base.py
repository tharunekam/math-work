from factors import factors,iterword
w=iterword('2',4);rots={w[j:]+w[:j] for j in range(len(w))}
for tau in range(16,32):
 candidates=factors(2*tau-5)
 roots={t[:tau] for t in candidates if t[:tau-5]==t[tau:]}
 assert (tau==16 and roots<=rots) or (tau!=16 and not roots)
 print(tau,len(candidates),len(roots),','.join(sorted(roots)))
