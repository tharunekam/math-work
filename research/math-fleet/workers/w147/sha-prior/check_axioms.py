"""Read all kernel axiom traces, including names with empty axiom sets."""
import json
from pathlib import Path
import sys

out = Path(sys.argv[1])
expected = {
    'PriorShaKernel': ['OMA_B6_Core.W147Export.primeKernel'],
    'RegisteredPrimeKernel': ['W147PrimeKernel.' + s for s in
                              ('raw_type_eq_registered', 'raw_zero_eq_registered', 'raw_scale_eq_registered', 'finite_prime_kernel')]
}
report = {}
for module, names in expected.items():
    lines = (out / (module + '.log')).read_text().splitlines()
    for name in names:
        matches = [line for line in lines if line.startswith("'" + name + "'")]
        assert len(matches) == 1, (name, matches)
        line = matches[0]
        if 'does not depend on any axioms' in line:
            axioms = []
        else:
            assert 'depends on axioms: [' in line and line.endswith(']'), line
            axioms = [s.strip() for s in line.split('[', 1)[1][:-1].split(',') if s.strip()]
        assert set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}, (name, axioms)
        report[name] = axioms
(out / 'axiom-audit.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps(report, indent=2))
