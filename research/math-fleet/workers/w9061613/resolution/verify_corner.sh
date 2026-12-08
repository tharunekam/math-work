#!/usr/bin/env bash
set -euo pipefail
side=$1
case "$side" in 9|15) ;; *) exit 2 ;; esac
source_root=$(pwd)
mkdir -p "$RUNNER_TEMP/pentomino-$side/replay" "$GITHUB_WORKSPACE/results"
cd "$RUNNER_TEMP/pentomino-$side"
out="$GITHUB_WORKSPACE/results"
exec > >(tee "$out/corner-$side.log") 2>&1
set -x
git -C "$GITHUB_WORKSPACE" rev-parse HEAD > "$out/commit-$side.txt"
curl --fail --location --retry 3 -o lean.tar.zst https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
echo '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  lean.tar.zst' | sha256sum --check
tar --zstd -xf lean.tar.zst --wildcards '*/bin/lean' '*/lib/lean/*.so*' '*/lib/lean/Init*.olean*' '*/lib/lean/Std*.olean*' '*/lib/libc++*' '*/lib/libunwind*'
export PATH="$PWD/lean-4.33.1-linux/bin:$PATH" LEAN_PATH="$PWD"
lean --version | tee "$out/compiler-$side.txt"
grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' "$out/compiler-$side.txt"
compile() { lean -j1 -DwarningAsError=true -o "${1%.lean}.olean" "$1"; }
cp "$source_root/NineHoles.lean" "$source_root/Zones.lean" .
compile NineHoles.lean
compile Zones.lean
sha256sum Zones.lean > "$out/zones-$side.sha256"
curl --fail --location --retry 3 -o cadical.deb https://deb.debian.org/debian/pool/main/c/cadical/cadical_2.1.3-3_amd64.deb
echo 'a87259c8fa8b5a19e90607a0077227b3a4c64777affd59ed34d22437c996bc25  cadical.deb' | sha256sum --check
dpkg-deb -x cadical.deb cadical
git init trimmer
git -C trimmer fetch --depth=1 https://github.com/arminbiere/lrat-trim.git 423194927df747528d5b7364806b5b77b2660c12
git -C trimmer checkout --detach FETCH_HEAD
(cd trimmer && ./configure && make -j2)
python3 "$source_root/nine/corner_cnf.py" "$source_root/nine/corner-classification.json" replay
printf '%s\n' 'd04cd40c6bc44ab7fd4bfc6ac5fbc580c12f87598a773fd33e2631a94b08cf84  replay/corner9.cnf' 'c7f151607c3b4ec1b26d6c2d195e6afd1cc639d9d79cccb7d354c93d0871006a  replay/corner15.cnf' | sha256sum --check
formula="replay/corner$side"
unsat() { local rc=0; "$@" || rc=$?; test "$rc" = 20; }
unsat cadical/usr/bin/cadical -q --plain --lrat --no-binary "$formula.cnf" "$formula.lrat"
unsat trimmer/lrat-trim -a "$formula.cnf" "$formula.lrat" "$formula.ascii"
python3 "$source_root/resolution/chains.py" "$formula.cnf" "$formula.ascii" "replay/chains$side.json"
python3 "$source_root/resolution/generate_lean.py" "$side"
python3 "$source_root/resolution/shard.py" "$side"
python3 "$source_root/resolution/page_modules.py" "$side"
cp "$source_root/resolution/Resolution.lean" "$source_root/resolution/ResolutionPages.lean" .
sha256sum *.lean > "$out/source-$side.sha256"
tar -czf "$out/lean-corner-$side.tar.gz" -- *.lean
compile Resolution.lean
compile ResolutionPages.lean
for module in Table"${side}"Part*.lean; do compile "$module"; done
compile "Data$side.lean"
for module in CertPage"${side}"_*.lean; do compile "$module"; done
compile "Check$side.lean"
printf '0\n' > "$out/exit-$side.txt"
