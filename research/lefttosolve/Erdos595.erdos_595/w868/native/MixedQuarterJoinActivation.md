# Activation of the mixed-provenance numerical join

All four individual interval theorems now have successful native Lean receipts.
Q0 and Q1 are the authenticated recovery outputs, Q2 and Q3 the complete second
wave outputs. The separately recorded ZIP and bundle SHA-256 inputs are pinned
in mixed-quarter-wave-pins.json; the first-wave pins are embedded in the driver.
The source of both the ordinary checker and typed join generator matches the
second-wave commit 725c9cff74c10c3a22d70677e185a0e02febcf28.

Reviewed the recovery producers' actual source/archive layout, receipt and
manifest schemas, the strict import validator and final join source generator.
The thirteen shared passing modules in the original Q0/Q1 and the Q2/Q3 logs
had byte-identical logged source and compiled companion hashes. Actual ZIP
contents and every shared module/companion are checked again by the driver.
The successful producer run metadata confirms attempt 1 and the exact source
heads. Direct raw job metadata was not available through the connector; the
job status endpoint confirmed both second-wave jobs successful, and the
driver performs the full independent GitHub job identity check on the runner.

The new workflow gates the real archive authentication and typed join on
syntax and synthetic negative tests (wrong producer head, wrong ZIP digest,
changed source, missing companion, missing public object, changed shared
object, missing quarter). These tests have not yet run. Independent agent
review remains offered, not returned. No full joined proof, finite graph
bridge, infinite original proof or credit is asserted at activation.
