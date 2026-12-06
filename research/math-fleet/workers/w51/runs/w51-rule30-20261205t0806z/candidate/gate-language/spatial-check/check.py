"""Check only the physical spatial-fork dependency closure with the pinned stock kernel."""
from pathlib import Path
from hashlib import sha256
import json
import os
import re
import subprocess
import sys

sys.stdout.reconfigure(encoding='utf-8')
sys.stderr.reconfigure(encoding='utf-8')

base = Path(__file__).resolve().parents[1]
out = Path(sys.argv[1]).resolve()
build = out / 'compiled'
out.mkdir(exist_ok=True, parents=True)
build.mkdir(exist_ok=True)
version = subprocess.check_output(['lean', '--version'], text=True).strip()
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
release = os.environ.get('LEAN_RELEASE_SHA256', '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235')
platforms = {'890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235':'x86_64-unknown-linux-gnu',
             '88c45aad985b5d2a8d925fe10bd1296bd35f66f408480ab182d3facccd065a9d':'aarch64-apple-darwin',
             'c39360867edfff6b090f20c16e18581c969ce839b71e813d76022ec04ec73e4d':'windows'}
assert release in platforms
if platforms[release] == 'windows':
    assert sys.platform == 'win32' and 'x86_64' in version
    assert 'windows' in version.lower() or 'mingw' in version.lower()
else:
    assert platforms[release] in version
receipt = {'lean': version, 'source_commit': os.environ['GITHUB_SHA'], 'run': os.environ['GITHUB_RUN_ID'],
           'release_sha256': release,
           'files': {}, 'root_proved': False}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
seen = set()
def compile_module(name):
    if name in seen:
        return
    seen.add(name)
    path = base / (name + '.lean')
    if not path.exists():
        options = [base.parent / collection / path.name for collection in ('period11-center','dense-periods','western-gap16','seven-history','center-coverage','center-eight')]
        available = [f for f in options if f.is_file()]
        assert len(available) == 1, name
        path = available[0]
    source = path.read_bytes()
    assert not re.search(rb'\b(?:sorry|admit|axiom|sorryAx|native_decide)\b', source), name
    for dep in re.findall(rb'^import (\w+)$', source, re.M):
        if dep != b'Init':
            compile_module(dep.decode())
    namespaces = re.findall(r'^namespace ([\w.]+)$', source.decode(), re.M)
    assert len(namespaces) == 1, (name, namespaces)
    names = [namespaces[0]+'.'+n for n in re.findall(r'^#print axioms (\w+)$', source.decode(), re.M)]
    assert names and len(names)==len(set(names))
    prefix = source + b'\n'
    audit = prefix + ''.join('#print axioms _root_.'+n+'\n' for n in names).encode()
    (out / (name+'.source.lean')).write_bytes(source)
    (build / (name+'.lean')).write_bytes(audit)
    cmd = ['lean', '-j1', '--json', '-o', name+'.olean', name+'.lean']
    timed_out = False
    timeout = {'W51KernelBv':180, 'W51PackedLawCalibration':600}.get(name)
    try:
        check = subprocess.run(cmd, cwd=build, env={**os.environ, 'LEAN_PATH':str(build)}, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired as expired:
        timed_out = True
        check = subprocess.CompletedProcess(cmd, None, expired.stdout or b'', expired.stderr or b'')
    (out/(name+'.stdout')).write_bytes(check.stdout)
    (out/(name+'.stderr')).write_bytes(check.stderr)
    reports, diagnostics = {}, []
    first = prefix.count(b'\n')+1
    for raw in check.stdout.splitlines():
        msg = json.loads(raw)
        data = msg.get('data','')
        if msg.get('severity') in ('warning','error'):
            diagnostics.append(msg)
        pos = msg.get('pos',{})
        ix = pos.get('line',0)-first
        if msg.get('severity')!='information' or pos.get('column')!=0 or not 0<=ix<len(names):
            continue
        n = names[ix]
        if data == f"'{n}' does not depend on any axioms":
            ax = []
        else:
            m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", data, re.DOTALL)
            assert m and m[1]==n, (name,n,data)
            ax = [a.strip() for a in m[2].split(',') if a.strip()]
        assert n not in reports
        reports[n] = ax
    obj = build/(name+'.olean')
    passed = (check.returncode==0 and not check.stderr and not diagnostics and set(reports)==set(names)
              and all(set(ax)<=allowed for ax in reports.values()) and obj.is_file() and obj.stat().st_size>0)
    receipt['files'][name] = {'source_sha256':sha256(source).hexdigest(), 'command':cmd, 'exit':check.returncode,
        'exports':names, 'axioms':reports, 'diagnostics':diagnostics, 'passed':passed,
        'timed_out':timed_out, 'timeout_seconds':timeout,
        'olean_sha256':sha256(obj.read_bytes()).hexdigest() if obj.exists() else None}
    interim = {**receipt, 'complete': False, 'passed': False}
    interim_file = out / 'partial-receipt.tmp'
    interim_file.write_text(json.dumps(interim, indent=2)+'\n')
    interim_file.replace(out / 'partial-receipt.json')
    print(f"{name}: {len(reports)}/{len(names)} exports, exit {check.returncode}, passed {passed}", flush=True)
    if not passed:
        for diagnostic in diagnostics:
            print(name, json.dumps(diagnostic, ensure_ascii=False), flush=True)
        if check.stderr:
            print(name, check.stderr.decode(errors='replace'), flush=True)
if len(sys.argv)>2:
    targets=sys.argv[2:]
elif os.environ.get('W51_SCOPED_CHANGES')=='1':
    changed=subprocess.check_output(['git','diff','--name-only','HEAD^','HEAD'],text=True).splitlines()
    groups={p.split('/candidate/',1)[1].split('/',1)[0] for p in changed if '/candidate/' in p and p.endswith('.lean')}
    targets=[]
    forced_request='research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z/research/forced-half/checker-targets.json'
    linear_request='research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z/research/black-shield/linear-clock-check-request.json'
    if linear_request in changed:
        index=json.loads(subprocess.check_output(['git','show','HEAD:'+linear_request],text=True))
        assert index['root']=='W51FiniteClock'
        assert subprocess.check_output(['git','rev-parse','HEAD:'+'research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z/candidate/seven-history/W51FiniteClock.lean'],text=True).strip()==index['blob']
        targets.append(index['root'])
    if forced_request in changed:
        request=json.loads(subprocess.check_output(['git','show','HEAD:'+forced_request],text=True))
        for name in request['kernel_targets']:
            assert re.fullmatch(r'W51[A-Za-z0-9]+',name)
            assert (base.parent/'seven-history'/(name+'.lean')).is_file()
            targets.append(name)
    if 'seven-history' in groups:
        seven={Path(p).stem for p in changed if '/candidate/seven-history/' in p and p.endswith('.lean')}
        direct={name for name in seven if name.startswith(('W51Forced','W51WhiteWall','W51Wall','W51EvenWall')) or name in {
            'W51IsolatedDriver','W51InitialValuation','W51MovingWhiteGap'}}
        targets.extend(sorted(direct))
        seven-=direct
        for target in ('W51FiniteClock','W51StrongClock','W51RoutedClock','W51ReturningFork','W51SparseContinuation','W51BoundedClockSharp','W51BoundedClock','W51PackedCone','W51StripProductCalibration','W51StripProductLayers','W51SparsePhaseModel','W51FiveStripSharpness','W51SparseRankObstruction','W51StripProduct','W51WideStrip','W51StripWarmup','W51SparseStripSharpness','W51SparseGapRules','W51SparseWindows','W51StripTemplates','W51FourteenStrip','W51LongerResetBlocks','W51SparseWhiteExtremal','W51SparseWhiteBounds','W51SmallBlockWave','W51CrossPrefix','W51BooleanPrefixModel','W51ResetDeficit','W51NineMasks','W51ResetLanguage','W51ExtremalWave','W51ResetSmallMaxima','W51RefinedPairCycle','W51RefinedPairArithmetic','W51RefinedPairTransfer','W51ResetExtremalCost','W51ResetCycleMean','W51ObservationGrowth','W51DelayObservation','W51SecondDelayDecode','W51ResetPathWitness','W51ResetPathExact','W51AdaptivePairPotential','W51AdaptivePairArithmetic','W51AdaptivePairCycle','W51AdaptivePairTransfer','W51WeightedPrefix','W51StrictScoreBounds','W51StrictPrefix','W51StrictPairPotential','W51StrictPairArithmetic','W51StrictPairTransfer','W51SharpPairCycle','W51SharpPairPotential','W51SharpPairArithmetic','W51SharpPairTransfer','W51SharpForbidden','W51SharpFinite','W51SharpScoreBounds'):
            if target in seven:
                targets.append(target)
        if seven & {'W51ReturningFork','W51RoutedClock','W51StrongClock'}:
            targets.append('W51FiniteClock')
        if seven & {'W51Triangle','W51ForbiddenRelay'}:
            targets.append('W51ForbiddenRelay')
        if seven & {'W51ResetLocality','W51SharpPrefix','W51SharpPrefixCalibration','W51SharpSplitCalibration'}:
            targets.extend(['W51SharpPrefixCalibration','W51SharpSplitCalibration'])
        if seven & {'W51WeightedReset','W51WeightedWave'}:
            targets.append('W51SharpPairTransfer')
        if 'W51TwentyTransfer' in seven:
            targets.append('W51TwentyTransfer')
        if 'W51TwentyArithmetic' in seven:
            targets.append('W51TwentyArithmetic')
        if 'W51TwentyPotential' in seven:
            targets.append('W51TwentyPotential')
        if seven & {'W51PackedLaw','W51PackedLawCalibration'}:
            targets.append('W51PackedLawCalibration')
        if seven & {'W51PotentialPlanes','W51PackedReset'}:
            targets.append('W51PackedReset')
        if 'W51PackedCalibration' in seven:
            targets.append('W51PackedCalibration')
        if 'W51BitParallel' in seven:
            targets.append('W51BitParallel')
        if 'W51MovingPairCycle' in seven:
            targets.append('W51MovingPairCycle')
        if 'W51MovingWave' in seven:
            targets.append('W51MovingWave')
        if 'W51MovingPairArithmetic' in seven:
            targets.append('W51MovingPairArithmetic')
        if seven & {'W51MovingPair','W51MovingPairGrowth'}:
            targets.append('W51MovingPairGrowth')
        if 'W51KernelBv' in seven:
            targets.append('W51KernelBv')
        if 'W51PairPotential' in seven:
            targets.append('W51PairPotential')
        if 'W51FiniteDriverWitness' in seven:
            targets.append('W51FiniteDriverWitness')
        if 'W51BlackPairDelay' in seven:
            targets.append('W51BlackPairDelay')
        if seven & {'W51DriverExtension','W51CommonDriverWitness','W51PeriodicDriverWitness'}:
            targets.append('W51PeriodicDriverWitness' if 'W51PeriodicDriverWitness' in seven else 'W51CommonDriverWitness')
        if seven & {'W51ShieldWitnessPhysical','W51FiniteWaveWitness'}:
            targets.append('W51FiniteWaveWitness')
        if 'W51ShieldLaw' in seven:
            targets.append('W51ShieldLaw')
        if 'W51ShieldArithmetic' in seven:
            targets.append('W51ShieldArithmetic')
        wave_sharp={'W51ShieldLightRay','W51ShieldBlackHalf','W51WaveSharp','W51WaveSharpResult'}
        if seven & wave_sharp:
            targets.append('W51WaveSharp')
        elif seven & {'W51BlackWave','W51WaveHorizon','W51WavePeriod'}:
            targets.append('W51WavePeriod')
        if any(n.startswith('W51Shield') and n not in wave_sharp for n in seven):
            targets.extend(['W51ShieldWitness','W51ShieldCalibration','W51ShieldIteration','W51ShieldTranslation'])
        if 'W51BlackTripleObservation' in seven:
            targets.append('W51BlackTripleObservation')
        if any(n.startswith('W51Diamond') or n=='W51CausalDiamond' for n in seven):
            targets.extend(['W51CausalDiamond','W51DiamondTrialExpand','W51DiamondTrialShrink','W51DiamondTrialEnd'])
        if 'W51CausalLift' in seven:
            targets.append('W51CausalLift')
        if any(n.startswith('W51Memory') for n in seven):
            targets.extend(['W51MemoryClock','W51MemoryPhysical'])
        if any(n.startswith('W51Coverage') for n in seven):
            targets.extend(['W51CoveragePhysical','W51CoverageTrial'])
        if any(n.startswith('W51Three') for n in seven):
            if (base.parent/'seven-history'/'W51ThreePages.lean').is_file():
                targets.extend(['W51ThreePhysical','W51ThreeDeadline'])
            else:
                targets.append('W51ThreeResult' if (base.parent/'seven-history'/'W51ThreeResult.lean').is_file() else 'W51ThreeCalibration')
        elif seven & {'W51EasternSynchronization','W51NineWitness'}:
            targets.append('W51NineWitness')
        elif any(n not in {'W51FiniteClock','W51StrongClock','W51RoutedClock','W51ReturningFork','W51SparseContinuation','W51BoundedClock','W51BoundedClockSharp','W51PackedCone','W51CausalLift','W51CausalDiamond','W51BlackTripleObservation','W51BlackWave','W51WaveHorizon','W51WavePeriod','W51WaveSharp','W51WaveSharpResult','W51FiniteWaveWitness','W51DriverExtension','W51CommonDriverWitness','W51PeriodicDriverWitness','W51BlackPairDelay','W51FiniteDriverWitness','W51PairPotential','W51KernelBv','W51MovingPair','W51MovingPairGrowth','W51MovingPairArithmetic','W51MovingWave','W51MovingPairCycle','W51PackedCalibration','W51BitParallel','W51PotentialPlanes','W51PackedReset','W51PackedLaw','W51PackedLawCalibration','W51TwentyArithmetic','W51TwentyPotential','W51TwentyTransfer','W51SharpPairCycle','W51SharpPairPotential','W51SharpPairArithmetic','W51SharpPairTransfer','W51SharpForbidden','W51SharpFinite','W51SharpScoreBounds','W51Triangle','W51ForbiddenRelay','W51ResetLocality','W51SharpPrefix','W51SharpPrefixCalibration','W51SharpSplitCalibration','W51WeightedReset','W51WeightedWave'} and not n.startswith(('W51Coverage','W51Memory','W51Diamond','W51Shield')) for n in seven):
            targets.append('W51SevenCatalogue')
    if 'dense-periods' in groups:
        dense={Path(p).stem for p in changed if '/candidate/dense-periods/' in p and p.endswith('.lean')}
        separated={'W51BlackSeparated','W51BlackBurstWitness'}
        if dense & separated:
            targets.append('W51BlackBurstWitness')
        if dense - separated:
            targets.extend(['W51DenseResetPhysical','W51DensePeriods','W51DenseOnline','W51DenseSharp'])
    if 'gate-language' in groups:
        gate={Path(p).stem for p in changed if '/candidate/gate-language/' in p and p.endswith('.lean')}
        recognition={'W51PhaseRecognition','W51SpatialDecode'}
        phase_forks={'W51PhaseForkIntervals','W51PhaseForkSchedule'}
        refinement={'W51PhaseTower','W51PhaseCongruence'}
        if gate & refinement:
            targets.append('W51PhaseCongruence')
        if gate & recognition:
            targets.append('W51SpatialDecode')
        if gate & phase_forks:
            targets.append('W51PhaseForkSchedule')
        if gate - recognition - phase_forks - refinement:
            targets.extend(['W51PhaseGrowth','W51PhysicalComplexity'])
    # Special-purpose prerequisites and old calibration checks can supplement a
    # changed source, but cannot represent its own compiler result.
    source_dirs = {base, base.parent/'seven-history', base.parent/'dense-periods'}
    changed_sources = {
        path.stem: path for path in map(Path, changed)
        if path.suffix == '.lean' and path.is_file() and path.resolve().parent in source_dirs
    }
    targets.extend(sorted(changed_sources))
    receipt['changed_lean_sources'] = {
        name: sha256(path.read_bytes()).hexdigest() for name, path in sorted(changed_sources.items())
    }
    if not targets:
        targets=['W51DenseResetPhysical','W51DensePeriods','W51PhaseGrowth','W51SevenCatalogue']
else:
    targets=['W51PhysicalForks','W51SpatialFork','W51SpatialComplexity','W51PhysicalComplexity','W51DenseSchedules','W51DenseBudget','W51DenseOnline','W51DenseSharp','W51DenseResetPhysical','W51PhaseGrowth','W51SevenCatalogue']
for top in targets:
    compile_module(top)

for name, digest in receipt.get('changed_lean_sources', {}).items():
    assert name in receipt['files'], ('changed module missing from kernel results', name)
    assert receipt['files'][name]['source_sha256'] == digest, ('changed source mismatch', name)
receipt['passed'] = all(r['passed'] for r in receipt['files'].values())
(out/'receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
if 'W51EasternSynchronization' in seen:
    location = base.parent / 'seven-history'
    replay = subprocess.run([sys.executable, str(location/'check_sync.py'), '--verify', str(location)], capture_output=True)
    (out / 'sync.stderr').write_bytes(replay.stderr)
    if replay.returncode != 0:
        print(replay.stderr.decode(), file=sys.stderr)
        raise SystemExit(replay.returncode)
    (out / 'sync.json').write_text(json.dumps(json.loads(replay.stdout), sort_keys=True)+'\n')
if 'W51ThreeWitness' in seen:
    location = base.parent / 'seven-history'
    for script, arguments, filename in [('check_witness_data.py', ['--verify',str(location)],'three-data.json'),
                                        ('all_columns.py', ['--verify-banks',str(location)], 'three-deadline.json'),
                                        ('check_last_driver.py', [], 'three-last-driver.json')]:
        replay = subprocess.run([sys.executable,str(location/script),*arguments],capture_output=True)
        (out/(filename+'.stderr')).write_bytes(replay.stderr)
        if replay.returncode:
            print(replay.stderr.decode(),file=sys.stderr)
            raise SystemExit(replay.returncode)
        (out/filename).write_text(json.dumps(json.loads(replay.stdout),sort_keys=True)+'\n')
if 'W51BlackSeparated' in seen:
    location=base.parent/'dense-periods'
    replay=subprocess.run([sys.executable,str(location/'check_separated.py'),'--verify',str(location)],capture_output=True)
    (out/'black-separated.stderr').write_bytes(replay.stderr)
    if replay.returncode:
        print(replay.stderr.decode(),file=sys.stderr)
        raise SystemExit(replay.returncode)
    (out/'black-separated.json').write_text(json.dumps(json.loads(replay.stdout),sort_keys=True)+'\n')
if 'W51SpatialDecode' in seen:
    replay=subprocess.run([sys.executable,str(base/'check_recognition.py'),'--verify',str(base)],capture_output=True)
    (out/'recognition.stderr').write_bytes(replay.stderr)
    if replay.returncode:
        print(replay.stderr.decode(),file=sys.stderr)
        raise SystemExit(replay.returncode)
    (out/'recognition.json').write_text(json.dumps(json.loads(replay.stdout),sort_keys=True)+'\n')
if 'W51PhaseForkSchedule' in seen:
    replay=subprocess.run([sys.executable,str(base/'check_fork_schedule.py'),'--verify',str(base)],capture_output=True)
    (out/'fork-schedule.stderr').write_bytes(replay.stderr)
    if replay.returncode:
        print(replay.stderr.decode(),file=sys.stderr)
        raise SystemExit(replay.returncode)
    (out/'fork-schedule.json').write_text(json.dumps(json.loads(replay.stdout),sort_keys=True)+'\n')
if 'W51MemoryForcing' in seen:
    import tempfile
    records = 'research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z/research/short-memory/'
    with tempfile.TemporaryDirectory() as temp:
        temp = Path(temp)
        for filename in ('audit.py','physical-points.json'):
            (temp/filename).write_bytes(subprocess.check_output(['git','show','HEAD:'+records+filename]))
        replay=subprocess.run([sys.executable,str(temp/'audit.py')],capture_output=True)
        (out/'short-memory.stderr').write_bytes(replay.stderr)
        if replay.returncode:
            print(replay.stderr.decode(),file=sys.stderr)
            raise SystemExit(replay.returncode)
        (out/'short-memory.json').write_text(json.dumps(json.loads(replay.stdout),sort_keys=True)+'\n')
if 'W51DiamondTrialEnd' in seen:
    import tempfile
    path='research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z/research/short-memory/center-first-ages.json'
    with tempfile.TemporaryDirectory() as temporary:
        ages=Path(temporary)/'ages.json'
        ages.write_bytes(subprocess.check_output(['git','show','HEAD:'+path]))
        location=base.parent/'seven-history'
        replay=subprocess.run([sys.executable,location/'check_diamond.py',location,ages],capture_output=True)
        (out/'nine-diamond.stderr').write_bytes(replay.stderr)
        if replay.returncode:
            print(replay.stderr.decode(),file=sys.stderr)
            raise SystemExit(replay.returncode)
        (out/'nine-diamond.json').write_text(json.dumps(json.loads(replay.stdout),sort_keys=True)+'\n')
if 'W51ShieldCalibration' in seen or 'W51ShieldResult' in seen:
    location=base.parent/'seven-history'
    replay=subprocess.run([sys.executable,location/'check_shield.py',location/'W51ShieldTable.lean'],capture_output=True)
    (out/'black-shield.stderr').write_bytes(replay.stderr)
    if replay.returncode:
        print(replay.stderr.decode(),file=sys.stderr)
        raise SystemExit(replay.returncode)
    (out/'black-shield.json').write_text(json.dumps(json.loads(replay.stdout),sort_keys=True)+'\n')
if 'W51WavePeriod' in seen:
    replay=subprocess.run([sys.executable,base.parent/'seven-history'/'check_wave.py'],capture_output=True)
    (out/'black-wave.stderr').write_bytes(replay.stderr)
    if replay.returncode:
        print(replay.stderr.decode(),file=sys.stderr)
        raise SystemExit(replay.returncode)
    (out/'black-wave.json').write_text(json.dumps(json.loads(replay.stdout),sort_keys=True)+'\n')
if 'W51CommonDriverWitness' in seen:
    location=base.parent/'seven-history'
    replay=subprocess.run([sys.executable,location/'check_driver.py','--verify',location],capture_output=True)
    (out/'common-driver.stderr').write_bytes(replay.stderr)
    if replay.returncode:
        print(replay.stderr.decode(),file=sys.stderr)
        raise SystemExit(replay.returncode)
    (out/'common-driver.json').write_text(json.dumps(json.loads(replay.stdout),sort_keys=True)+'\n')
if 'W51BlackPairDelay' in seen:
    location=base.parent/'seven-history'
    replay=subprocess.run([sys.executable,location/'check_pair_delay.py',location/'W51BlackPairDelay.lean'],capture_output=True)
    (out/'pair-delay.stderr').write_bytes(replay.stderr)
    if replay.returncode:
        print(replay.stderr.decode(),file=sys.stderr)
        raise SystemExit(replay.returncode)
    (out/'pair-delay.json').write_text(json.dumps(json.loads(replay.stdout),sort_keys=True)+'\n')
raise SystemExit(0 if receipt['passed'] else 1)
