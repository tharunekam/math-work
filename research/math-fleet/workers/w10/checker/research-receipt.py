"""Report a research-lemma compile, never an official root acceptance."""
import hashlib
import json
from pathlib import Path
import re
import sys

results = Path(sys.argv[1])
names = ['OMA.A353709PrefixCover.three_mask_cover_before',
         'OMA.A353709PrefixCover.prefix_three_mask_cover',
         'OMA.A353709PrefixCover.cubic_bound_at_choice',
         'OMA.A353709PrefixCover.growth_cubic']
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
messages = []
parse_errors = []
path = results / 'lean-messages.jsonl'
if path.exists():
    for index, line in enumerate(path.read_text().splitlines(), 1):
        if not line.strip():
            continue
        try:
            messages.append(json.loads(line))
        except json.JSONDecodeError:
            parse_errors.append(index)
errors = [m for m in messages if m.get('severity') == 'error']
reports = {}
for name in names:
    pattern = re.compile(r"^'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
    for message in messages:
        match = pattern.fullmatch(str(message.get('data', '')).strip())
        if match:
            reports[name] = [] if match.group(1) is None else [x.strip() for x in match.group(1).split(',') if x.strip()]
rc = (results / 'research.exit').read_text().strip()
proof = results / 'PrefixCover.lean'
receipt = {
    'kind': 'research_lemma_compile',
    'target': 'oeis-a353709',
    'full_root_accepted': False,
    'official_tools_check_sh_run': False,
    'kernel_compile_success': rc == '0' and not errors and not parse_errors,
    'axioms_allowed': set(reports) == set(names) and all(set(xs) <= allowed for xs in reports.values()),
    'axioms': reports,
    'declarations': names,
    'source_sha256': hashlib.sha256(proof.read_bytes()).hexdigest(),
    'evidence_commit': (results / 'evidence-commit.txt').read_text().strip(),
    'canonical_checker_source_commit': 'a863f1f4d19cd28d108a7c9d19934c556da2caff',
    'formal_conjectures_commit': '9097e2f90e66d2f6244209cb1c07f7120d17ec53',
    'mathlib_commit': '0df444a360eaa60ab8c11dca51a86af692955474',
    'exit_code': rc,
    'compiler_errors': errors,
    'json_parse_error_lines': parse_errors,
    'limitation': 'These lemmas establish a finite-prefix three-mask cover and an index-cubed growth bound; the original bijectivity statement is not proved.'
}
(results / 'research-receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
