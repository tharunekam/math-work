# Positive integral inputs through generator coefficient four

On the shell with maximum absolute generator coefficient four, none of the 772 translated sections ever gives a positive integer input on either positive Pell orbit. The exact conjugate-norm bound leaves 6,992 finite evaluations, each checked as a rational number. The largest individual stopping bound is 15915342819026656522445011774705927. Every word at this radius represents a nonregular section.

Together the radius-two computation, the radius-three shell, and the radius-four shell cover 1,459 sections. The first 251 sections include the seven regular ones. All other 1,452 sections have now been tested at every positive Pell parameter. This concerns the three specified generators and the four torsion translations.

The attached ledger contains the exact bound, number of evaluations, and results for each coefficient word. The verification scripts and proof are in this directory. Run `exceptional_shell.py 3 4 PART 4 new-shell-4-PART.jsonl` with PART equal to 0, 1, 2, then 3. Run `pack_shell.py 4` to check coverage and both ledger hashes.
