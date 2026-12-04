# Exact inverse sieve with a fixed positive input

## Scope and status

This is active MO511399 research, not a solution or a Lean submission. The planned new rectangle fixes a=1 and 161≤b≤512, with b<c≤10^12 and positive inputs1≤x≤10^6. It retains precisely models for which x=1 is an input. Earlier W10 inverse coverage had b≤160; this extends the coefficient direction, not a repeated generic group-word scan.

The C++ verifier completed an internal independent direct-product comparison on280 small anchor models (2≤b≤16,c≤2000,x≤300), matching every input and count, and recovered exactly the known five inputs1,8,12,25,840 of (1,2,53) through1000. These controls are not evidence for the large rectangle. The first16 b values are a timing pilot; completed bounds will be recorded in a separate receipt after the actual run. Counts are capped at6, so a reported six-model gets exact verification of every displayed input. Sources and results must receive independent review.

## Exhaustive generation within the stated rectangle

Write (x+1)(bx+1)=s²d with d positive squarefree. Since these factors are coprime to x, so is s. The product is a square exactly when cx+1=d k² for some positive integer k. Reduction modulo x gives k²≡s² modx. Thus k≡s r modx for a unique square root r of1 modulox. All such roots are obtained by the exact prime-power lists and CRT. The finite interval for k is determined by b<c≤C.

For each generated c, the additional x=1 condition is checked by writing2(b+1)=s0²d0 and requiring c+1=d0*k0². Each b has one counter per k0 and stores the first six inputs; no coefficient is missed in this anchor class. All arithmetic bounds are checked, square roots are corrected using integer multiplication, and final displayed products use unsigned128-bit integers.

No assertion is made about x>10^6, a≠1, absent x=1, b outside the interval, or c beyond the cap.
