#!/usr/bin/env bash
set -euo pipefail
audit_dir=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$audit_dir/../../c/ratio6/ct-conics"
gp_bin=${GP:-gp}
"$gp_bin" -fq -s 525M ../../next-ratio/fields.gp ../pair.gp ../mask3/anchor_basis.gp ../mask3/mask3sel.gp ../extra-symbols/sources.gp first.gp second_reduction.gp finite_support.gp type-method/verify.gp "$audit_dir/local_audit.gp"
