# A sharp obstruction at lag four

Write L for the enlarged 53,452-pair left contribution and R for the four-pair right contribution of the Rule 30 singleton. At every phase, L(t+4) is the complement of L(t), while R(t+4)=R(t). For any relative translation s and any unknown forcing sequence I, put B(t)=L(t) XOR R(s+t) XOR I(t). Then

    B(t) XOR B(t+4) = NOT(I(t) XOR I(t+4)).

Every equality I(t)=I(t+4) thus forces a positive output at t or at t+4. For any interval J of phases, the number of those equalities on J is at most the number of positive B values on J plus the number on J+4. In particular, if the interior is four-periodic then every eight-phase interval has precisely four positive outputs, independently of the relative translation. A zero output at density one would require the interior to alternate at lag four at density one. Applying that observation to the center still requires identifying the entire remaining forcing. This local identity alone gives no such estimate.

Candidate Lean source is separately staged with a strict replay pending.
