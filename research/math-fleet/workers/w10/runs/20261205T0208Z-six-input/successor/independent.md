# W10 successor preflight · 2026-12-05 04:02 UTC

**The open goal is six distinct positive integer inputs on one triple of distinct positive integer slopes.** Sadowski’s unbounded five-input construction and the registered five-input lower bound passed pinned Lean run 47470369443. The most recent fully successful receipt I inspected, run 47473976057, also verifies `MO511399.Orbit.no_three_marks` under its exact tangent and chord hypotheses. Run 47475958776 passed those eight sources again and failed on the ninth, `EightPair.lean`. A successful receipt is still required for the repaired source.

The fixed-eight group searches completed finite word balls on 128 curves. The matched-pair packet excludes every coefficient for off-ratio equal-squareclass pairs in its two exact boxes, and excludes the other affine maps aligning two branch roots at all heights. These leave unequal-squareclass pairs, arbitrary marked cubics and unrestricted inputs open. The published twelve examples have exactly their five known inputs through 10²⁵⁰. Companion shells 6/7 and shifted multipliers already have working directories.

**Suggested experiment.** Deform all five signed ordinates while keeping their five inputs. Start with the twelve rows in published/table.json. For each of 16 sign choices modulo overall negation, denote the signed ordinates by $y_i$, the inputs by $x_i$ and the original cubic by $F$. Choose a nonzero rational affine polynomial $h$ for which the fourth divided difference of $y_i h(x_i)$ vanishes. This is one linear equation in two coefficients. Interpolate the resulting values by a cubic $H$. Then

$$F_s(X)=F(X)+2sH(X)+s^2 h(X)^2$$

has the five squared values $(y_i+s h(x_i))^2$ for every rational $s$.

Test each new positive slope $a\le10^4$ by solving $F_s(-1/a)=0$ exactly in $s$. Its nonzero constant term leaves at most two rational solutions. Keep $s\ne0$ when $F_s(0)$ is a nonzero rational square and $F_s/F_s(0)$ splits into three distinct positive integral slopes. The other slopes have no height cap. Each survivor immediately has five positive integer square values. Deduplicate coefficient triples against existing receipts and run the exact Pell projector for a sixth. This changes multiple slopes while fixing every original mark. The archived replacement searches fixed two slopes. The experiment has not been run.
