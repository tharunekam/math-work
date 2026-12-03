from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parents[3]
source = root / 'next-math/scout/a379773/corrected-tail.md'
out = Path(__file__).resolve().parent
expected = '493678e2d574faf68e746c54ee2943a8b435ea90741072d5788a6d79cabbbebd'
assert hashlib.sha256(source.read_bytes()).hexdigest() == expected
raw = source.read_text().split('\n', 1)[1]

# Keep the frozen mathematical manuscript unchanged; typeset its plain-text
# inline formulas explicitly, excluding display math, code and hyperlinks.
formulas = {
 'p_i^{l_i}>p_{r+1}p_{r+2}': r'p_i^{l_i}>p_{r+1}p_{r+2}',
 'M(W)=∏p_i^{W_i}': r'M(W)=\prod p_i^{W_i}',
 'F(E+1_j)≥G(E)': r'F(E+1_j)\ge G(E)',
 'N=p_{r+1}M(E)': r'N=p_{r+1}M(E)',
 'e_j↦e_j+1': r'e_j\mapsto e_j+1',
 'A_{−r}≥e_r B_{1,−r}+δ C_{−r}': r'A_{-r}\ge e_r B_{1,-r}+\delta C_{-r}',
 'C_{-r}/A_{-r}≤(3/4)^{r−1}': r'C_{-r}/A_{-r}\le(3/4)^{r-1}',
 '(⌊e/2⌋+1)/e≤3/4': r'(\lfloor e/2\rfloor+1)/e\le3/4',
 'A_{−i}−δC_{−i}≥0': r'A_{-i}-\delta C_{-i}\ge0',
 'A_{−i}≥C_{−i}': r'A_{-i}\ge C_{-i}',
 'd=e−2l_i≥2': r'd=e-2l_i\ge2',
 'e=e_i≥2l_i+2': r'e=e_i\ge2l_i+2',
 'P=p_{r−14}≥67': r'P=p_{r-14}\ge67',
 'p_{r+1}p_{r+2}<P³': r'p_{r+1}p_{r+2}<P^3',
 '591666768000=2⁷3⁴5³7³11³': r'591666768000=2^7 3^4 5^3 7^3 11^3',
 'a−⌊a/2⌋−1': r'a-\lfloor a/2\rfloor-1',
 '⌈d/2⌉+1≤d': r'\lceil d/2\rceil+1\le d',
 '(⌊e/2⌋+1)/e': r'(\lfloor e/2\rfloor+1)/e',
 'δ=e_j mod 2': r'\delta=e_j\bmod 2',
 '1≤r≤16': r'1\le r\le16',
 'r=17,…,32': r'r=17,\ldots,32',
 'G(E)=A−C': r'G(E)=A-C',
 'p_j/p_{r+1}': r'p_j/p_{r+1}',
 'p_{r+2}≤V': r'p_{r+2}\le V',
 'M(W)<N': r'M(W)<N', 'F(W)≥G(E)': r'F(W)\ge G(E)',
 'M(E)≤B': r'M(E)\le B', '2^a·3': r'2^a\cdot3',
 'e_i≤u_i': r'e_i\le u_i', '0≤i<e': r'0\le i<e',
 'P>2³¹': r'P>2^{31}', 'P=2³¹': r'P=2^{31}',
 '2¹⁵P': r'2^{15}P', '2¹⁶P': r'2^{16}P',
 'V²<L³': r'V^2<L^3', 'e₁≥3': r'e_1\ge3',
 'r≥33': r'r\ge33', 'r≥17': r'r\ge17', 'r≥2': r'r\ge2',
 'e_r≥3': r'e_r\ge3', 'e_r=2': r'e_r=2', 'e≥3': r'e\ge3',
 'a≥3': r'a\ge3', '2i≤e': r'2i\le e', 'i>e/2': r'i>e/2',
 'N≤B': r'N\le B', 'j≤r': r'j\le r', 'j=r': r'j=r',
 '(e−1)/e': r'(e-1)/e', '10³⁴': r'10^{34}',
 'C_{−i}': r'C_{-i}', 'p_{r+1}': r'p_{r+1}', 'p_{r+2}': r'p_{r+2}',
 'p_i': r'p_i', 'l_i': r'l_i', 'e_j': r'e_j',
}
pattern = re.compile('|'.join(re.escape(x) for x in sorted(formulas, key=len, reverse=True)))
parts = re.split(r'(\$\$.*?\$\$|`[^`]*`|\[[^\]]*\]\([^)]*\))', raw, flags=re.S)
for i in range(0, len(parts), 2):
    parts[i] = pattern.sub(lambda m: '$'+formulas[m.group()]+'$', parts[i])
raw = ''.join(parts)
raw = raw.replace(
    r'F(E)=A-B_1-C+D,\qquad A=\prod e,\quad B_1=\prod(e-1),\quad C=\prod(\lfloor e/2\rfloor+1),\quad D=\prod\lfloor e/2\rfloor.',
    r'''\begin{gathered}
F(E)=A-B_1-C+D,\\
A=\prod e,\quad B_1=\prod(e-1),\quad
C=\prod(\lfloor e/2\rfloor+1),\quad D=\prod\lfloor e/2\rfloor.
\end{gathered}''')
body = subprocess.run(['pandoc', '--from=markdown+tex_math_dollars', '--to=latex', '--wrap=none'],
                      input=raw, capture_output=True, text=True, check=True).stdout
body = body.replace('\\subsection{', '\\section{')
preamble = r'''\documentclass[11pt]{article}
\usepackage[a4paper,margin=23mm,top=21mm,bottom=21mm]{geometry}
\usepackage[utf8]{inputenc}
\usepackage{amsmath,amssymb,amsthm}
\DeclareUnicodeCharacter{00B2}{\ensuremath{{}^{2}}}
\DeclareUnicodeCharacter{00B3}{\ensuremath{{}^{3}}}
\DeclareUnicodeCharacter{00B7}{\ensuremath{\cdot}}
\DeclareUnicodeCharacter{00B9}{\ensuremath{{}^{1}}}
\DeclareUnicodeCharacter{03B4}{\ensuremath{\delta}}
\DeclareUnicodeCharacter{2074}{\ensuremath{{}^{4}}}
\DeclareUnicodeCharacter{2075}{\ensuremath{{}^{5}}}
\DeclareUnicodeCharacter{2076}{\ensuremath{{}^{6}}}
\DeclareUnicodeCharacter{2077}{\ensuremath{{}^{7}}}
\DeclareUnicodeCharacter{2081}{\ensuremath{{}_{1}}}
\DeclareUnicodeCharacter{21A6}{\ensuremath{\mapsto}}
\DeclareUnicodeCharacter{220F}{\ensuremath{\prod}}
\DeclareUnicodeCharacter{2212}{\ensuremath{-}}
\DeclareUnicodeCharacter{2264}{\ensuremath{\le}}
\DeclareUnicodeCharacter{2265}{\ensuremath{\ge}}
\DeclareUnicodeCharacter{2308}{\ensuremath{\lceil}}
\DeclareUnicodeCharacter{2309}{\ensuremath{\rceil}}
\DeclareUnicodeCharacter{230A}{\ensuremath{\lfloor}}
\DeclareUnicodeCharacter{230B}{\ensuremath{\rfloor}}
\usepackage{microtype,booktabs,longtable,array,calc}
\usepackage[unicode,hidelinks,pdftitle={The last nonpowerful record in OEIS A379773},pdfauthor={Open Math Agents research contributor tharunekam}]{hyperref}
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\setlength{\parskip}{3pt plus 1pt minus 1pt}
\setlength{\parindent}{0pt}
\setlength{\emergencystretch}{2em}
\raggedbottom
\begin{document}
\begin{center}
{\LARGE\bfseries The last nonpowerful record\\in OEIS A379773\par}
\vspace{7pt}
{\normalsize A computer-assisted proof of the corrected infinite tail\par}
\vspace{4pt}
{\small 1 December 2026\par}
\end{center}
'''
tex = out / 'last-nonpowerful-record.tex'
pdf = out / 'last-nonpowerful-record.pdf'
tex.write_text(preamble + body + '\n\\end{document}\n')
with tempfile.TemporaryDirectory(dir=out) as temp:
    build = Path(temp)
    shutil.copy2(tex, build / tex.name)
    local_format = root / 'tmp/pdfs/mo503885/texbuild/pdflatex.fmt'
    env = os.environ.copy()
    if local_format.exists():
        shutil.copy2(local_format, build / 'pdflatex.fmt')
        shutil.copy2(local_format.with_name('pdftex.map'), build / 'pdftex.map')
        env['TEXMF'] = '{/usr/share/texlive/texmf-dist,/usr/share/texmf}'
        env['TEXFORMATS'] = str(build)
        env['TEXFONTMAPS'] = str(build) + ':/usr/share/texlive/texmf-dist/fonts/map//:/usr/share/texmf/fonts/map//'
        env['TEXMFVAR'] = str(build)
        env['TEXMFCONFIG'] = str(build)
    for _ in range(2):
        p = subprocess.run(['pdflatex', '-interaction=nonstopmode', '-halt-on-error', tex.name],
                           cwd=build, env=env, capture_output=True, text=True)
        (out / 'paper-build.log').write_text(p.stdout + '\n' + p.stderr)
        if p.returncode:
            raise SystemExit(p.returncode)
    shutil.copy2(build / pdf.name, pdf)
receipt = {'source_sha256': expected, 'pdf_bytes': pdf.stat().st_size,
           'pdf_sha256': hashlib.sha256(pdf.read_bytes()).hexdigest(),
           'tex_sha256': hashlib.sha256(tex.read_bytes()).hexdigest()}
(out / 'paper-build.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt))
