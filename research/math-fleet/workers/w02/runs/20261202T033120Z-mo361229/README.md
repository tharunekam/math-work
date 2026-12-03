# Detecting integral domains from finite ring quotients

The [three-page paper](profinite-domains.pdf) answers Andrei Jaikin-Zapirain's question. If two finitely generated commutative rings have isomorphic profinite completions as abstract rings and one is an integral domain, then the other is an integral domain. The proof follows Laurent Moret-Bailly’s 2020 suggestion to use zeta functions. It combines Serre’s arithmetic component-count theorem with local dimension and reducedness. [Original question and comments](https://mathoverflow.net/questions/361229)

| File | Contents |
| --- | --- |
| [proof.md](proof.md) | Complete written argument in Markdown, with standard theorem references |
| [profinite-domains.tex](profinite-domains.tex) | Standalone source for the typeset paper |
| [independent-review.md](independent-review.md) | Independent review of the mathematical reasoning and target alignment |
| [source-audit.md](source-audit.md) | Prior work, source attribution and scope of the project checks |
| [live-status.json](live-status.json) | Selected public fields from a dated project status check |
| [MANIFEST.sha256](MANIFEST.sha256) | SHA-256 digests of the seven packet files |

The [registered Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/091a154a1986ed72c5c96c2ba347bf4a3bfb4a8e/statements/mo-361229.lean) represents the profinite completion as compatible residues in all finite ring quotients. The manuscript proves the abstract ring isomorphism formulation. A proof accepted by the project’s Lean checker remains outstanding. In particular, an application of Serre’s theorem in Lean would require a verified version of the arithmetic zeta component-count result, along with the other algebraic bridges in the proof. No priority or project credit is claimed for this packet.

From this directory, run `sha256sum -c MANIFEST.sha256` to check the files. To typeset the paper, run `pdflatex profinite-domains.tex` twice with the standard `amsmath`, `amssymb`, `amsthm`, `geometry` and `hyperref` packages installed.
