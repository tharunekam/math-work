#!/usr/bin/env bash
set -euo pipefail
root="${RUNNER_TEMP:?RUNNER_TEMP is required}/ced9-lean"
mkdir -p "$root" result
curl --fail --location --retry 3 --retry-max-time 300 --max-time 180 \
  --output "$root/lean.tar.zst" \
  https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
(cd "$root" && echo '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  lean.tar.zst' | sha256sum -c -)
tar --zstd -xf "$root/lean.tar.zst" -C "$root"
rm "$root/lean.tar.zst"
export PATH="$root/lean-4.33.1-linux/bin:$PATH"
echo "$root/lean-4.33.1-linux/bin" >> "$GITHUB_PATH"
lean --version | tee result/lean-version.txt
grep -Fq 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 result/lean-version.txt
python3 -I - <<'PY'
import datetime, hashlib, json, pathlib, shutil, subprocess
def digest(p):
    with open(p,'rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
data = {
    'session_id': 'sess-20261211-2240-ced9',
    'verified_archive_sha256': '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235',
    'release_url': 'https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst',
    'lean_version': subprocess.check_output(['lean','--version'],text=True).strip(),
    'binary_sha256': {name:digest(shutil.which(name)) for name in ('lean','leanchecker')},
    'utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
}
pathlib.Path('result/toolchain.json').write_text(json.dumps(data,indent=2)+'\n')
PY
