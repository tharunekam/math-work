"""Materialize the two E107 mixed-quartet adapters from immutable @dzako source."""
import hashlib


def generate(case: str, src: str) -> dict[str, str]:
    """Return the Std-only proof sources for H4.R1.H1 or H4.R1.H4."""
    cases = {
        'H4.R1.H1': (1, 'ac7eca8ba06b332a6f211f61ff1001efc2bbc71a'),
        'H4.R1.H4': (4, '1345dc7bfe83ed570726148e32bbb8ac1ab62034'),
    }
    n, blob_hash = cases[case]
    raw = src.encode()
    if hashlib.sha1(f'blob {len(raw)}\0'.encode() + raw).hexdigest() != blob_hash:
        raise ValueError(f'Unexpected source for {case}')
    tag = f'H{n}'
    module = f'Dzako{tag}'
    space = 'E107.Mixed.' + module
    cite = src[src.index('-- Credit:'):src.index('/-!')]
    certificate_begin = src.index('set_option maxHeartbeats 0 in', src.index('end JN'))
    blocks = src[src.index('namespace JP'):certificate_begin]
    core = src[src.index('namespace CC8'):src.index('private def NoMono5')].rsplit('namespace CC8', 1)[0]
    core = core.replace('  intro a b c\n  revert a b\n  fin_cases c <;> decide +kernel', '  decide +kernel')
    checks = src[certificate_begin:src.index('open CC8 in\ntheorem OMA.solution')].rsplit('set_option maxHeartbeats 0 in', 1)[0]
    check_type = checks[checks.index('CC8.empty'):checks.index(':= by')].strip()
    dispatch = src[src.index('  have hw : Witness g := by'):]
    replacements = {
        'hcent.2.2.2': 'c3', 'hcent.2.2.1': 'c2', 'hcent.2.1': 'c1', 'hcent.1': 'c0',
        'hflank.1': 'f0', 'hflank.2': 'f1', 'hsplit.1': 's0', 'hsplit.2': 's1',
        'exact hm5': 'exact E107.Mixed.noMono5 L', 'exact hm6': 'exact E107.Mixed.noMono6 L',
        'exact hj44': 'exact E107.Mixed.noJoined44 L', 'exact hj53': 'exact E107.Mixed.noJoined53 L',
    }
    for old, new in replacements.items():
        dispatch = dispatch.replace(old, new)
    name = f'close_h4_r1_h{n}'
    checking = f'{name}_from_checks'
    region = f'.h4_r1_h{n}'
    return {
        module + 'Core': f'import Std.Tactic\n\n{cite}namespace {space}\n{core}\nend {space}\n',
        module + 'Blocks': f'import {module}Core\n\n{cite}namespace {space}\n{blocks}\nend {space}\n',
        module + 'Adapter': (
            f'import {module}Blocks\nimport MixedQuartetTransfer\n\n{cite}'
            f'namespace E107.Mixed\nopen {space} {space}.CC8\n\n'
            f'theorem {checking} (certificate_checks :\n  {check_type}) : Closes {region} := by\n'
            '  intro g L signs\n  obtain ⟨c0,c1,c2,c3,f0,f1,s0,s1⟩ := signs\n'
            f'  have hp : {space}.CC8.Packet g := packet L\n{dispatch}\n'
            f'#print axioms {checking}\nend E107.Mixed\n'
        ),
        f'RegionH4R1H{n}': (
            f'import {module}Adapter\n\n{cite}namespace E107.Mixed\nopen {space}\n\n{checks}\n'
            f'theorem {name} : Closes {region} := {checking} certificate_checks\n\n'
            f'#print axioms {name}\nend E107.Mixed\n'
        ),
    }
