import datetime, hashlib, json, pathlib, resource, subprocess, time
root = pathlib.Path(__file__).resolve().parent
src = root / 'SixRedReflected.lean'
audit = root / 'SixRedReflectedAudit.lean'
cmd = ['bash', 'resume/green/formal/check-light.sh', str(audit)]
started = datetime.datetime.now(datetime.timezone.utc).isoformat()
t0 = time.monotonic()
proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
log = root / 'reflected-audit.log'
log.write_bytes(proc.stdout)
result = {'kind':'lightweight_lean_kernel_check', 'target_status':'conditional_lemma_only', 'full_H4_proved':False, 'official_checker_run':False, 'command':cmd, 'started_at':started, 'elapsed_seconds':time.monotonic()-t0, 'exit_code':proc.returncode, 'maximum_child_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss, 'source':src.name, 'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(), 'audit_source':audit.name, 'audit_source_sha256':hashlib.sha256(audit.read_bytes()).hexdigest(), 'log':log.name, 'log_sha256':hashlib.sha256(proc.stdout).hexdigest()}
(root/'reflected-checker-receipt.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
print(proc.stdout.decode())
raise SystemExit(proc.returncode)
