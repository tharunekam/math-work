# Rank 21 with nine prescribed entries and a tenth entry at most 678

Among all increasing B₃ rows with first nine entries [0,6,14,23,47,68,120,252,324] and tenth entry at most 678, the exact rank-21 cubic price is 5284/4913. The witness in GlobalDepthTwentyOneWitness has tenth entry 540.

The strict rational cap gives only nine possible tenth entries up to 678. All 69,126 resulting twelfth-rank subtrees were exhausted over 135,801,405 visited nodes, with zero cheaper completions. The JSON receipt contains per-tenth-entry counts. This is a native exact lower bound together with the known upper witness.

Run `node verify_twentyone_prescribed_ten.mjs X` separately for each tenth entry X in the receipt. The replay validates the prefix before traversing it. With no argument it rechecks the original tenth entry 540.
