#!/usr/bin/env bash
# Preserve every original native object while keeping the finite verification on the runner's own disk.
set -euo pipefail
destination=$1
test ! -e "$destination"
mkdir "$destination"
free_kib=$(df -Pk "$destination" | awk 'NR==2 {print $4}')
if ((free_kib >= 42 * 1024 * 1024)); then
  df -h "$destination"
  exit 0
fi
if ! command -v mkfs.btrfs >/dev/null; then
  sudo apt-get -qq update
  sudo apt-get -qq install --no-install-recommends btrfs-progs
fi
# mktemp creates a fresh regular file. Its sparse logical size covers the full geometric
# and membership imports. Original file hashes are checked after decompression.
volume=$(mktemp "$RUNNER_TEMP/w382-kernel-volume.XXXXXXXX")
truncate -s 64G "$volume"
mkfs.btrfs -q -K "$volume"
sudo mount -o loop,compress-force=zstd:3,noatime "$volume" "$destination"
sudo chown "$(id -u):$(id -g)" "$destination"
df -h "$destination"
