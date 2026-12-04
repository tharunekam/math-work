# Batch 7: restricted cubic bound and exact signature repair

The previous pinned run, 47420664033 at source commit
`afd57668d3612cd53fa1f727032f9417109cf6de`, compiled all eleven source
modules with empty stdout and stderr. Its third independent audit module
failed because unfolding a classical finite filter did not identify the
decidability instance in a separately stated literal filter. The complete
failed receipt is preserved in `attempt-6`; it is not a passing audit.

The global exchange guard now proves equality of those finite sets by
extensionality before rewriting. The runner collects all independent guard
failures before rejecting the packet, without relaxing any signature or axiom
requirement.

Four additional modules complete a restricted argument. They identify the
literal root-pair charge budget with an actual finite graph edge count, bound
its square by the cube of the number of roots, combine private vertices and
singleton charges in one budget, and derive `N^2 <= 16*a^3`. The final graph
theorem explicitly assumes that every vertex of the selected maximum
independent set has a private neighbor. It does not assert that arbitrary
C4-free graphs have this property. The numerical constant 16 is sharp for the
abstract arithmetic assumptions at `N=4, a=e=1`; no graph sharpness is claimed.

The requested batch has fifteen source modules, fifteen independent guards,
and fifty-eight named axiom reports. All new modules are unverified drafts
until the pinned runner returns a clean receipt. The exact Erdős 159 root
still has one `sorry`, and no upstream submission is ready.
