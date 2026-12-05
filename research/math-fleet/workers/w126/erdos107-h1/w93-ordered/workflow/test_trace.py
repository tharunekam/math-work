"""Test the staged workflow's exact shell pipeline on five representative child exits."""
from pathlib import Path
import json,sys,subprocess,tempfile,yaml
p=Path(sys.argv[1]);steps=yaml.safe_load(p.read_text())['jobs']['verify']['steps']
run=next(v['run'] for v in steps if '/usr/bin/time -v -o /out/resource-usage.txt' in v.get('run',''))
a=run.index('exec 9> >(');b=run.index('cat /sys/fs/cgroup/memory.events > /out/memory-after.txt',a)
trace=run[a:b].strip();out=[]
gnu_time=Path('/usr/bin/time').is_file()
with tempfile.TemporaryDirectory(dir=p.parent.resolve()) as d:
 root=Path(d)
 for n in (0,1,124,137,139):
  fake=root/'checker.sh';fake.write_text(f'set -uo pipefail\nMSGS="$(bash -c "exit {n}")"; RC=$?\n[ "$RC" = 0 ] && exit 0\nexit 1\n')
  script=trace.replace('/out/',str(root)+'/')+'\nexit "$rc"\n'
  v=subprocess.run(['bash','-c',script,'bash','bash','-x',str(fake)],capture_output=True,text=True)
  raw=(root/'compile-command.exit').read_text().strip()
  if raw!=str(n) or v.returncode!=int(n!=0) or v.stderr or v.stdout:raise ValueError((n,raw,v))
  out.append([n,int(raw),v.returncode])
print(json.dumps({'bash_trace_controls':out,'local_timer':'GNU time' if gnu_time else 'workflow cgroup-only fallback','checker_bytes_modified':False,'observed_fields':['configured_compile_exit','captured_compile_exit','outer_checker_exit']},indent=2))
