#!/usr/bin/env python3
"""Check exact research lemmas in an isolated runner. Not the OMA checker."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

parser = argparse.ArgumentParser()
parser.add_argument('--fc', required=True, type=Path)
parser.add_argument('--lean', required=True, type=Path)
parser.add_argument('--results', required=True, type=Path)
scope = parser.add_mutually_exclusive_group()
for flag, name in [('--dyadic','VerifiedDyadicGuard'), ('--rulers','VerifiedRulerGuard'), ('--spectral','VerifiedSpacingGuard')]:
    scope.add_argument(flag, dest='guard', action='store_const', const=name)
parser.set_defaults(guard='ResearchGuard')
args = parser.parse_args()
root = Path(__file__).resolve().parent.parent
fc, lean, results = args.fc.resolve(), args.lean.resolve(), args.results.resolve()
results.mkdir(parents=True, exist_ok=True)
out = results / 'lib' / 'lean'
out.mkdir(parents=True, exist_ok=True)
pin = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
actual_pin = subprocess.check_output(['git', '-C', str(fc), 'rev-parse', 'HEAD'], text=True).strip()
if actual_pin != pin:
    raise SystemExit('Formal Conjectures pin mismatch')
version = subprocess.check_output([str(lean), '--version'], text=True).strip()
if '4.33.1' not in version:
    raise SystemExit('Lean version mismatch')
mathlib_pin = '0df444a360eaa60ab8c11dca51a86af692955474'
actual_mathlib = subprocess.check_output(
    ['git', '-C', str(fc / '.lake/packages/mathlib'), 'rev-parse', 'HEAD'], text=True).strip()
if actual_mathlib != mathlib_pin:
    raise SystemExit('Mathlib pin mismatch')
source_paths = ['upper/CubicPsdTools.lean', 'upper/FiniteSidonChecks.lean', 'lower/SingerCompression.lean', 'lower/InvolutionCubicOrbit.lean', 'lower/DisplacementPlateau.lean', 'upper/SpatialGramIdentity.lean', 'lower/WindowCorrelation.lean', 'upper/MissingDifferenceLocalizer.lean', 'lower/SingerBoundary.lean', 'lower/CyclicBoundary.lean', 'lower/BoseChowlaField.lean', 'lower/CyclicWindowLower.lean', 'lower/PrimePowerIntervals.lean', 'lower/CyclicWindowSurplus.lean', 'lower/PrimePowerSurplus.lean', 'lower/BoseRelativeDifference.lean', 'lower/WindowOscillation.lean', 'lower/IntervalCharacter.lean', 'lower/BoseFourierRuler.lean', 'lower/WindowApplication.lean', 'lower/PrimePowerFourierWindows.lean', 'lower/BoseSevenCompression.lean', 'lower/CyclicCropVariance.lean', 'lower/CyclicCropBound.lean', 'lower/EmptyArcLift.lean', 'lower/GridPuncture.lean', 'lower/BoseEmptyWindow.lean', 'lower/PrimePowerEmptyArc.lean', 'lower/GridSharpness.lean', 'lower/EmptyArcExtension.lean', 'lower/QuarticResultant.lean', 'lower/TwoSiteLoci.lean', 'lower/BoseMomentArithmetic.lean', 'lower/PhaseCount.lean', 'lower/FiniteRingCertificate.lean', 'lower/BinaryRingCertificate.lean', 'lower/QuadraticRingCertificate.lean', 'lower/CertifiedBoseLine.lean', 'lower/CertifiedTraceNorm.lean', 'lower/BoseQuarticBridge.lean', 'lower/BoseQuarticInterval.lean', 'lower/BosePhaseWindow.lean', 'lower/SmallQuarticRulers.lean', 'lower/BoseQuarticField.lean', 'lower/BoseQuarticRelative.lean', 'lower/OneOmissionScalar.lean', 'lower/HermiteNodes.lean', 'lower/HermitePolynomial.lean', 'lower/HermiteTail.lean', 'lower/BoseThreeWeights.lean', 'lower/BoseWindowPolynomial.lean', 'lower/BoseCriticalMoment.lean', 'lower/BoseOneOmission.lean', 'lower/BoseOmittedSite.lean', 'lower/BoseOmittedCycle.lean', 'lower/BosePrimitiveCycle.lean', 'lower/BoseQuarticCriterion.lean', 'lower/BoseQuarticConstruction.lean', 'lower/BoseChosenGenerator.lean', 'lower/CertifiedExactRulers.lean', 'lower/CertifiedQuarticInterval.lean', 'lower/CertifiedQuarticExamples.lean', 'lower/FiveMarkSharpness.lean', 'lower/BoundaryWeilSieve.lean', 'lower/FiniteSieveMoment.lean', 'lower/PrimitivePointSieve.lean', 'lower/SquarefreeDivisorSieve.lean', 'lower/CyclicCoverSieve.lean', 'lower/PrimitiveExceptionalTraces.lean', 'lower/PrimorialSieveGrowth.lean', 'lower/PrimeSieveProfile.lean', 'upper/EisensteinCarryGap.lean', 'upper/EisensteinCyclicGap.lean', 'upper/EisensteinInertPrime.lean', 'upper/EisensteinGapConstruction.lean', 'upper/EisensteinUnboundedDefect.lean', 'lower/SingerLagGram.lean', 'lower/SingerWeightedGram.lean', 'lower/SingerLagExact.lean', 'lower/CertifiedPhaseWindow.lean', 'lower/CertifiedPhaseExamples.lean', 'lower/SingerCDFTransport.lean', 'lower/SingerSignedDensity.lean', 'lower/SingerLagDeficit.lean', 'lower/UniformSpacingBridge.lean', 'lower/CyclicSpacingDefect.lean', 'lower/SingerCyclicLags.lean', 'lower/SingerSmoothedLags.lean', 'lower/SingerFourierPair.lean', 'lower/SingerUniformFourier.lean', 'lower/CanonicalLindstrom.lean', 'lower/ExactDoublingObstruction.lean', 'lower/SmallDyadicDrop.lean', 'lower/DyadicDropCount.lean', 'lower/SingerStationaryLags.lean', 'lower/SingerCyclicDeficit.lean', 'lower/SingerOneGap.lean', 'lower/SingerCumulativeLags.lean', 'lower/prime-row-stress/SortedSidonCertificate.lean', 'lower/prime-row-stress/RowSidonCertificate.lean', 'lower/RokickiDogon606.lean', 'lower/RokickiDogon1312.lean', 'lower/RokickiDogon2046.lean', 'lower/SingerScoreEnvelope.lean', 'lower/SingerTerminalBound.lean', 'lower/FiniteSidonSpacing.lean', 'lower/CyclicGapInterval.lean']
source_text = '\n'.join((root / path).read_text() for path in source_paths)
if re.search(r'\b(?:sorry|admit|axiom|unsafe|partial|native_decide|sorryAx)\b', source_text):
    raise SystemExit('Forbidden source token')
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join([str(out), str(fc / '.lake/build/lib/lean')] + [str(p / '.lake/build/lib/lean')
    for p in sorted((fc / '.lake/packages').iterdir()) if p.is_dir()])
env['LEAN_NUM_THREADS'] = '1'
receipt = {
    'scope': 'Finite Sidon constructions, cyclic interval and character bounds, and polynomial moment identities. Each declaration in ResearchGuard is audited on a successful run. The asymptotic Erdős 30 theorem remains open.',
    'audited_guard': args.guard,
    'official_oma_verdict': None,
    'full_target_proved': False,
    'formal_conjectures_pin': actual_pin,
    'lean_version': version,
    'mathlib_pin': actual_mathlib,
    'lake_manifest_sha256': hashlib.sha256((fc / 'lake-manifest.json').read_bytes()).hexdigest(),
    'lean_binary_sha256': hashlib.sha256(lean.read_bytes()).hexdigest(),
    'evidence_commit': os.environ.get('GITHUB_SHA'),
    'workflow_run_id': os.environ.get('GITHUB_RUN_ID'),
    'started_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'steps': [],
}

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def save():
    (results / 'RESEARCH_KERNEL_RECEIPT.json').write_text(json.dumps(receipt, indent=2) + '\n')

def compile_source(source, package_root, module):
    dest = out.joinpath(*module.split('.')).with_suffix('.olean')
    dest.parent.mkdir(parents=True, exist_ok=True)
    command = [str(lean), '-j1', '-M6144', '--root=' + str(package_root),
               '-o', str(dest), str(source)]
    started = time.monotonic()
    try:
        p = subprocess.run(command, cwd=package_root, env=env, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900 if module.startswith('RokickiDogon') else 240)
        text, code = p.stdout, p.returncode
    except subprocess.TimeoutExpired as e:
        text = (e.stdout or b'')
        if isinstance(text, bytes):
            text = text.decode(errors='replace')
        text += '\nCHECKER_TIMEOUT\n'
        code = 124
    log = results / (module.replace('.', '_') + '.log')
    log.write_text(text)
    record = {'source': str(source), 'source_sha256': sha(source),
              'command': command, 'exit_code': code,
              'seconds': time.monotonic() - started,
              'log': log.name, 'log_sha256': sha(log)}
    if source.parent != root / 'ci':
        record['clean_source_output'] = (text == '')
    if code == 0:
        record['olean_sha256'] = sha(dest)
    receipt['steps'].append(record)
    save()
    print(json.dumps(record), flush=True)
    print(text, flush=True)
    return code == 0 and record.get('clean_source_output', True)

modules = [
    (root / 'upper/CubicPsdTools.lean', root / 'upper', 'CubicPsdTools'),
    (root / 'upper/FiniteSidonChecks.lean', root / 'upper', 'FiniteSidonChecks'),
    (root / 'lower/SingerCompression.lean', root / 'lower', 'SingerCompression'),
    (root / 'lower/InvolutionCubicOrbit.lean', root / 'lower', 'InvolutionCubicOrbit'),
    (root / 'lower/DisplacementPlateau.lean', root / 'lower', 'DisplacementPlateau'),
    (root / 'upper/SpatialGramIdentity.lean', root / 'upper', 'SpatialGramIdentity'),
    (root / 'lower/WindowCorrelation.lean', root / 'lower', 'WindowCorrelation'),
    (root / 'upper/MissingDifferenceLocalizer.lean', root / 'upper', 'MissingDifferenceLocalizer'),
    (root / 'lower/SingerBoundary.lean', root / 'lower', 'SingerBoundary'),
    (root / 'lower/CyclicBoundary.lean', root / 'lower', 'CyclicBoundary'),
    (root / 'lower/BoseChowlaField.lean', root / 'lower', 'BoseChowlaField'),
    (root / 'lower/CyclicWindowLower.lean', root / 'lower', 'CyclicWindowLower'),
    (root / 'lower/PrimePowerIntervals.lean', root / 'lower', 'PrimePowerIntervals'),
    (root / 'lower/CyclicWindowSurplus.lean', root / 'lower', 'CyclicWindowSurplus'),
    (root / 'lower/PrimePowerSurplus.lean', root / 'lower', 'PrimePowerSurplus'),
    (root / 'lower/BoseRelativeDifference.lean', root / 'lower', 'BoseRelativeDifference'),
    (root / 'lower/WindowOscillation.lean', root / 'lower', 'WindowOscillation'),
    (root / 'lower/IntervalCharacter.lean', root / 'lower', 'IntervalCharacter'),
    (root / 'lower/BoseFourierRuler.lean', root / 'lower', 'BoseFourierRuler'),
    (root / 'lower/WindowApplication.lean', root / 'lower', 'WindowApplication'),
    (root / 'lower/PrimePowerFourierWindows.lean', root / 'lower', 'PrimePowerFourierWindows'),
    (root / 'lower/BoseSevenCompression.lean', root / 'lower', 'BoseSevenCompression'),
    (root / 'lower/CyclicCropVariance.lean', root / 'lower', 'CyclicCropVariance'),
    (root / 'lower/CyclicCropBound.lean', root / 'lower', 'CyclicCropBound'),
    (root / 'lower/EmptyArcLift.lean', root / 'lower', 'EmptyArcLift'),
    (root / 'lower/GridPuncture.lean', root / 'lower', 'GridPuncture'),
    (root / 'lower/BoseEmptyWindow.lean', root / 'lower', 'BoseEmptyWindow'),
    (root / 'lower/PrimePowerEmptyArc.lean', root / 'lower', 'PrimePowerEmptyArc'),
    (root / 'lower/GridSharpness.lean', root / 'lower', 'GridSharpness'),
    (root / 'lower/EmptyArcExtension.lean', root / 'lower', 'EmptyArcExtension'),
    (root / 'lower/QuarticResultant.lean', root / 'lower', 'QuarticResultant'),
    (root / 'lower/TwoSiteLoci.lean', root / 'lower', 'TwoSiteLoci'),
    (root / 'lower/BoseMomentArithmetic.lean', root / 'lower', 'BoseMomentArithmetic'),
    (root / 'lower/PhaseCount.lean', root / 'lower', 'PhaseCount'),
    (root / 'lower/FiniteRingCertificate.lean', root / 'lower', 'FiniteRingCertificate'),
    (root / 'lower/BinaryRingCertificate.lean', root / 'lower', 'BinaryRingCertificate'),
    (root / 'lower/QuadraticRingCertificate.lean', root / 'lower', 'QuadraticRingCertificate'),
    (root / 'lower/CertifiedBoseLine.lean', root / 'lower', 'CertifiedBoseLine'),
    (root / 'lower/CertifiedTraceNorm.lean', root / 'lower', 'CertifiedTraceNorm'),
    (root / 'lower/BoseQuarticBridge.lean', root / 'lower', 'BoseQuarticBridge'),
    (root / 'lower/BoseQuarticInterval.lean', root / 'lower', 'BoseQuarticInterval'),
    (root / 'lower/BosePhaseWindow.lean', root / 'lower', 'BosePhaseWindow'),
    (root / 'lower/SmallQuarticRulers.lean', root / 'lower', 'SmallQuarticRulers'),
    (root / 'lower/BoseQuarticField.lean', root / 'lower', 'BoseQuarticField'),
    (root / 'lower/BoseQuarticRelative.lean', root / 'lower', 'BoseQuarticRelative'),
    (root / 'lower/OneOmissionScalar.lean', root / 'lower', 'OneOmissionScalar'),
    (root / 'lower/HermiteNodes.lean', root / 'lower', 'HermiteNodes'),
    (root / 'lower/HermitePolynomial.lean', root / 'lower', 'HermitePolynomial'),
    (root / 'lower/HermiteTail.lean', root / 'lower', 'HermiteTail'),
    (root / 'lower/BoseThreeWeights.lean', root / 'lower', 'BoseThreeWeights'),
    (root / 'lower/BoseWindowPolynomial.lean', root / 'lower', 'BoseWindowPolynomial'),
    (root / 'lower/BoseCriticalMoment.lean', root / 'lower', 'BoseCriticalMoment'),
    (root / 'lower/BoseOneOmission.lean', root / 'lower', 'BoseOneOmission'),
    (root / 'lower/BoseOmittedSite.lean', root / 'lower', 'BoseOmittedSite'),
    (root / 'lower/BoseOmittedCycle.lean', root / 'lower', 'BoseOmittedCycle'),
    (root / 'lower/BosePrimitiveCycle.lean', root / 'lower', 'BosePrimitiveCycle'),
    (root / 'lower/BoseQuarticCriterion.lean', root / 'lower', 'BoseQuarticCriterion'),
    (root / 'lower/BoseQuarticConstruction.lean', root / 'lower', 'BoseQuarticConstruction'),
    (root / 'lower/BoseChosenGenerator.lean', root / 'lower', 'BoseChosenGenerator'),
    (root / 'lower/CertifiedExactRulers.lean', root / 'lower', 'CertifiedExactRulers'),
    (root / 'lower/CertifiedQuarticInterval.lean', root / 'lower', 'CertifiedQuarticInterval'),
    (root / 'lower/CertifiedQuarticExamples.lean', root / 'lower', 'CertifiedQuarticExamples'),
    (root / 'lower/FiveMarkSharpness.lean', root / 'lower', 'FiveMarkSharpness'),
    (root / 'lower/BoundaryWeilSieve.lean', root / 'lower', 'BoundaryWeilSieve'),
    (root / 'lower/FiniteSieveMoment.lean', root / 'lower', 'FiniteSieveMoment'),
    (root / 'lower/PrimitivePointSieve.lean', root / 'lower', 'PrimitivePointSieve'),
    (root / 'lower/SquarefreeDivisorSieve.lean', root / 'lower', 'SquarefreeDivisorSieve'),
    (root / 'lower/CyclicCoverSieve.lean', root / 'lower', 'CyclicCoverSieve'),
    (root / 'lower/PrimitiveExceptionalTraces.lean', root / 'lower', 'PrimitiveExceptionalTraces'),
    (root / 'lower/PrimorialSieveGrowth.lean', root / 'lower', 'PrimorialSieveGrowth'),
    (root / 'lower/PrimeSieveProfile.lean', root / 'lower', 'PrimeSieveProfile'),
    (root / 'upper/EisensteinCarryGap.lean', root / 'upper', 'EisensteinCarryGap'),
    (root / 'upper/EisensteinCyclicGap.lean', root / 'upper', 'EisensteinCyclicGap'),
    (root / 'upper/EisensteinInertPrime.lean', root / 'upper', 'EisensteinInertPrime'),
    (root / 'upper/EisensteinGapConstruction.lean', root / 'upper', 'EisensteinGapConstruction'),
    (root / 'upper/EisensteinUnboundedDefect.lean', root / 'upper', 'EisensteinUnboundedDefect'),
    (root / 'lower/SingerLagGram.lean', root / 'lower', 'SingerLagGram'),
    (root / 'lower/SingerWeightedGram.lean', root / 'lower', 'SingerWeightedGram'),
    (root / 'lower/SingerLagExact.lean', root / 'lower', 'SingerLagExact'),
    (root / 'lower/CertifiedPhaseWindow.lean', root / 'lower', 'CertifiedPhaseWindow'),
    (root / 'lower/CertifiedPhaseExamples.lean', root / 'lower', 'CertifiedPhaseExamples'),
    (root / 'lower/SingerCDFTransport.lean', root / 'lower', 'SingerCDFTransport'),
    (root / 'lower/SingerSignedDensity.lean', root / 'lower', 'SingerSignedDensity'),
    (root / 'lower/SingerLagDeficit.lean', root / 'lower', 'SingerLagDeficit'),
    (root / 'lower/UniformSpacingBridge.lean', root / 'lower', 'UniformSpacingBridge'),
    (root / 'lower/CyclicSpacingDefect.lean', root / 'lower', 'CyclicSpacingDefect'),
    (root / 'lower/SingerCyclicLags.lean', root / 'lower', 'SingerCyclicLags'),
    (root / 'lower/SingerSmoothedLags.lean', root / 'lower', 'SingerSmoothedLags'),
    (root / 'lower/SingerFourierPair.lean', root / 'lower', 'SingerFourierPair'),
    (root / 'lower/SingerUniformFourier.lean', root / 'lower', 'SingerUniformFourier'),
    (root / 'lower/CanonicalLindstrom.lean', root / 'lower', 'CanonicalLindstrom'),
    (root / 'lower/ExactDoublingObstruction.lean', root / 'lower', 'ExactDoublingObstruction'),
    (root / 'lower/SmallDyadicDrop.lean', root / 'lower', 'SmallDyadicDrop'),
    (root / 'lower/DyadicDropCount.lean', root / 'lower', 'DyadicDropCount'),
    (root / 'lower/SingerStationaryLags.lean', root / 'lower', 'SingerStationaryLags'),
    (root / 'lower/SingerCyclicDeficit.lean', root / 'lower', 'SingerCyclicDeficit'),
    (root / 'lower/SingerOneGap.lean', root / 'lower', 'SingerOneGap'),
    (root / 'lower/SingerCumulativeLags.lean', root / 'lower', 'SingerCumulativeLags'),
    (root / 'lower/prime-row-stress/SortedSidonCertificate.lean', root / 'lower/prime-row-stress', 'SortedSidonCertificate'),
    (root / 'lower/prime-row-stress/RowSidonCertificate.lean', root / 'lower/prime-row-stress', 'RowSidonCertificate'),
    (root / 'lower/RokickiDogon606.lean', root / 'lower', 'RokickiDogon606'),
    (root / 'lower/RokickiDogon1312.lean', root / 'lower', 'RokickiDogon1312'),
    (root / 'lower/RokickiDogon2046.lean', root / 'lower', 'RokickiDogon2046'),
    (root / 'lower/SingerScoreEnvelope.lean', root / 'lower', 'SingerScoreEnvelope'),
    (root / 'lower/SingerTerminalBound.lean', root / 'lower', 'SingerTerminalBound'),
    (root / 'lower/FiniteSidonSpacing.lean', root / 'lower', 'FiniteSidonSpacing'),
    (root / 'lower/CyclicGapInterval.lean', root / 'lower', 'CyclicGapInterval'),
    (root / 'ci/ResearchGuard.lean', root / 'ci', 'ResearchGuard'),
]

guard_name = receipt['audited_guard']
if args.guard != 'ResearchGuard':
    by_name = {name: (source, package_root, name) for source, package_root, name in modules}
    guard_file = root / 'ci' / (guard_name + '.lean')
    def imports(source):
        return set(re.findall(r'^import (\w+)$', source.read_text(), re.M))
    required = set()
    pending = imports(guard_file)
    while pending:
        name = pending.pop()
        if name not in required:
            required.add(name)
            pending.update((imports(by_name[name][0]) & by_name.keys()) - required)
    modules = [row for row in modules if row[2] in required]
    modules.append((guard_file, root / 'ci', guard_name))

ok = True
save()
for source, package_root, module in modules:
    if module == args.guard and not ok:
        continue
    if not compile_source(source, package_root, module):
        ok = False

def audit_guard(module):
    guard_text = (results / (module + '.log')).read_text()
    report_pattern = re.compile(
        r"^'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: "
        r"\[([\w.]+(?:,\s*[\w.]+)*)\])[ \t]*$", re.M)
    matches = list(report_pattern.finditer(guard_text))
    reports = [(m[1], m[2]) for m in matches if m[2] is not None]
    empty = [m[1] for m in matches if m[2] is None]
    guard_file = root / 'ci' / (module + '.lean')
    expected = re.findall(r'^#print axioms (.+)$', guard_file.read_text(), re.M)
    found = {m[1] for m in matches}
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    unexpected = {a.strip() for _, names in reports for a in names.split(',')
                  if a.strip() not in allowed}
    extra_output = report_pattern.sub('', guard_text).strip().splitlines()
    unique = len(matches) == len(found) and len(expected) == len(set(expected))
    details = {'axiom_reports': reports, 'axiom_free': empty, 'extra_output': extra_output,
               'duplicate_reports_or_requests': not unique,
               'missing_axiom_reports': sorted(set(expected) - found),
               'unexpected_axioms': sorted(unexpected)}
    return set(expected) == found and unique and not unexpected and not extra_output, details

if ok:
    ok, audit = audit_guard(args.guard)
    receipt.update(audit)

for guard_name, receipt_key in [('VerifiedCoreGuard', 'verified_core'), ('VerifiedNextGuard', 'verified_next'), ('VerifiedConstructionGuard', 'verified_construction')]:
    source = root / 'ci' / (guard_name + '.lean')
    imports = set(re.findall(r'^import (\w+)$', source.read_text(), re.M))
    passed = {Path(step['source']).stem for step in receipt['steps'] if step['exit_code'] == 0 and step.get('clean_source_output', True)}
    if imports <= passed:
        guard_ok = compile_source(source, root / 'ci', guard_name)
        step = receipt['steps'].pop()
        details = {}
        if guard_ok:
            guard_ok, details = audit_guard(guard_name)
        receipt[receipt_key] = {'succeeded': guard_ok, 'step': step,
                                'modules': sorted(imports), **details}
        ok = ok and guard_ok

receipt['kernel_commands_and_axiom_audit_succeeded'] = ok
receipt['completed_at'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
save()
sys.exit(0 if ok else 1)
