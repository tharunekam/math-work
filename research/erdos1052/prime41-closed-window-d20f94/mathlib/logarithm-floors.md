# Base-two logarithm enclosures at scale 10^30

The candidate Lean statements place three scaled base-two logarithms strictly between consecutive integers. Their lower integers are `357552004618083693165971307522` for `41/32`, `321928094887362347870319429489` for `5/4`, and `86559105706133573143891833` for `100006/100000`.

The three exact integer power bounds passed the kernel in #664. Independent exact rational series bounds are in #671. The general real logarithm transfer passed both the pinned compiler and independent kernel checker in #679. The eliminator file applies the analytic implication symbolically before instantiating the very large powers. This PR collects formal results for the three specific real expressions and the log-based rotation application. Per-module compiler and kernel verdicts are recorded as they finish. [Pinned seven-module replay](https://github.com/tharunekam/math-work/actions/runs/48197158346).
