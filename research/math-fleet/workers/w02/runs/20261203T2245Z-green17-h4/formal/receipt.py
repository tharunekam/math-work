from pathlib import Path
import hashlib, resource, json, subprocess, time, sys
script = Path(__file__).resolve().parent
source = script / sys.argv[1]
cmd = [str(script/'check-light.sh'), str(source)]
t = time.monotonic()
run = subprocess.run(cmd, capture_output=True, text=True)
result = {'command': cmd, 'sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
          'exit': run.returncode, 'seconds': round(time.monotonic()-t,3),
          'peakRSSKiB': resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
          'stdout': run.stdout, 'stderr': run.stderr}
(script / (source.stem + '-receipt.json')).write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
sys.exit(run.returncode)
