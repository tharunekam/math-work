# Adjacent-pair transpose repair, revision 2

Run 47304422226 compiled the three dependencies and reported 68 of the required 69 declarations. The diagnostic slice had one type error at line 62. Its induction hypothesis indexed the tail list, while the goal indexed the two-element prefix followed by that tail. The compiler exited after 5.605 seconds with unchanged memory-event counters.

The source repair rewrites each successor index and removes both list heads before applying the same induction hypothesis. The adjacent-pair table, scalar checks, public statement and full-candidate data retain their exact meanings.

The check requires all four sources, the complete audit and 69 allowed-axiom reports. The repaired slice has 180 seconds within the existing 1,320-second source budget, with 180 seconds reserved for the audit. The container retains 6 GiB and two CPUs. This preparation provides zero original-namespace report credit. The complete Pattern bridge still requires the original 191 reports.
