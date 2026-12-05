#!/usr/bin/env bash
set -euo pipefail

segment=$1
first=$((START_TRIAL + segment * BLOCK_SIZE))
destination="results/segment-$segment"
mkdir -p "$destination"
./search "$FIELD_ORDER" "$SEARCH_SEED" "$first" "$BLOCK_SIZE" "$SWEEPS" > "$destination/witnesses.jsonl"
python3 "$SOURCE_DIR/verify.py" --output "$destination/receipt.json" \
  --q "$FIELD_ORDER" --seed "$SEARCH_SEED" --first "$first" --count "$BLOCK_SIZE" \
  --sweeps "$SWEEPS" "$destination/witnesses.jsonl"
sha256sum "$destination/witnesses.jsonl" "$destination/receipt.json" > "$destination/SHA256SUMS"
echo "$GITHUB_SHA" > "$destination/source-commit.txt"
