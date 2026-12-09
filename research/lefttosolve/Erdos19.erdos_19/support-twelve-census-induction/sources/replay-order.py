"""Check arbitrary-order coverage using the compiled four-level catalogue."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shlex
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('lean', type=Path)
parser.add_argument('sources', type=Path)
parser.add_argument('evidence', type=Path)
args = parser.parse_args()
kernel, sources, evidence = (v.resolve() for v in (args.lean, args.sources, args.evidence))
version = subprocess.check_output([str(kernel), '--version'], text=True)
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
assert (evidence/'E19CensusFirst4.olean').stat().st_size
report = {}
for name, declarations in {
    'E19CensusBound': ['minimum_three','profile','length_le_eleven','complete'],
    'E19CensusOrder': ['Geometry.perm','ordered_legal','arrange','of_legal','cover'],
    'E19UnorderedFour': ['covers'],
}.items():
    source = (sources/(name+'.lean')).read_bytes()
    (evidence/(name+'.lean')).write_bytes(source)
    argv = [str(kernel), '-j1', '-DElab.async=false', '-DwarningAsError=true',
            '--json', '-o', name+'.olean', name+'.lean']
    (evidence/(name+'.command')).write_text('LEAN_PATH=. '+shlex.join(argv)+'\n')
    result = subprocess.run(argv, cwd=evidence, env={**os.environ,'LEAN_PATH':'.'}, capture_output=True)
    (evidence/(name+'.stdout')).write_bytes(result.stdout)
    (evidence/(name+'.stderr')).write_bytes(result.stderr)
    (evidence/(name+'.exit')).write_text(str(result.returncode)+'\n')
    assert result.returncode == 0 and not result.stderr, (name,result.stdout,result.stderr)
    messages = [json.loads(line) for line in result.stdout.splitlines()]
    assert len(messages) == len(declarations)
    for short,msg in zip(declarations,messages):
        assert msg['severity'] == 'information'
        full = name+'.'+short
        match = re.fullmatch(r"'(.+)' depends on axioms: \[([^\]]+)\]",msg['data'])
        assert msg['data'] == "'"+full+"' does not depend on any axioms" or (
            match and match.group(1) == full and
            set(match.group(2).split(', ')) <= {'propext','Quot.sound','Classical.choice'})
    report[name] = {'source_sha256':sha256(source).hexdigest(),
                    'axioms':[msg['data'] for msg in messages]}
(evidence/'unordered-four-replay.json').write_text(json.dumps(report,indent=2)+'\n')
print('Verified all ten declarations, including E19UnorderedFour.covers')
