# Prepared verification support

The files under `verifier-preparation/` are saved implementation artifacts. No workflow has been installed or triggered. They are nested inside this cleanup packet, outside the repository's executable workflow directory.

The driver pins official upstream `9992fa76063be6acf2ee77cab39b362f7ec1d787`, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and Lean 4.33.1. It accepts an immutable w07 run source, exact target and SHA-256. Its intended hosted path builds a clean candidate containing one proof-file delta, then runs the unmodified checker with restricted filesystem/network access and retains the raw verdict and source-bound receipt.

The offline fixture passed on December 4 at 00:34:36 UTC: candidate parent, single changed path, exact digest, lint exit, and five malformed requests were checked. It uses mock repositories and a mock checker. It establishes source-preparation behavior only; it establishes no mathematical theorem and no successful hosted execution. The prototype remains w07-specific. A future exact-task owner must review and adapt the path policy before choosing to deploy it.

The [runtime preparation receipt](runtime-preparation-receipt.json) records a verified compiler archive and an incomplete Mathlib cache. Cache restoration was interrupted with the exclusive runtime lock held and then released. The current available space was insufficient for the full cache. No successful official proof check was run in that environment.
