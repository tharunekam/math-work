"""Record the completed first-red-80 proof and the sealed 03:12 PR cohort."""
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json


ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "balanced-repaired"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    state = json.loads((OUT / "STATE-profile-progress.json").read_bytes())
    manifest = json.loads((OUT / "first-red80-kernel.json").read_bytes())
    artifact = OUT / manifest["artifact"]
    assert digest(artifact) == manifest["artifact_sha256"]
    assert manifest["theorem"] == "OMA.GreenP110Replay.FirstRed80_seed"
    assert manifest["first_red_profile"] == 12
    native = state["native_kernel"]
    native["complete_profile12"] = {
        "profile": 12,
        "theorem": manifest["theorem"],
        "checked_modules": manifest["checked_module_count"],
        "search_positions": 56964,
        "source_receipt_archive": "native-kernel/window-profiles/" + artifact.name,
        "archive_sha256": manifest["artifact_sha256"],
        "manifest": "native-kernel/window-profiles/first-red80-kernel.json",
        "standard_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "scope": "The complete actual H3 red4/blue4 case has passed the pinned Lean kernel.",
    }
    native["complete_profile14"]["scope"] = (
        "The complete actual H3 red6/blue6 case has passed the pinned Lean kernel."
    )
    native["completed_full_profiles"] = [12, 14]
    native["remaining_full_profiles"] = list(range(12)) + [13]
    native["completion_scope"] = (
        "Profiles 12 and 14 are complete kernel proofs tied to the exact source masks. "
        "The remaining thirteen full profiles require complete kernel coverage. "
        "The original and clean-fork stock release gates remain pending."
    )
    native["fast_window"]["first_red_80_unconditional_kernel_progress"] = {
        "positions": 56964,
        "required_modules": 271,
        "verified_complete_prefix": 271,
        "scope": "Every numerical module and the source-exact final seed adapter passed.",
    }
    native["independent_positive_RUP_residual"]["scope"] = (
        "Third complete checked proof of the bounded H2 residual. "
        "Full-profile completion is recorded separately."
    )
    state["first_red_80"]["remaining"] = "Original and clean-fork stock checks."
    state["first_red_80"]["complete_kernel_theorem"] = manifest["theorem"]
    state["latest_all_author_supplement"] = {
        "from": "2026-12-07T02:36:00Z",
        "cutoff": "2026-12-07T03:12:00Z",
        "distinct_pr_head_pairs": 280,
        "native_snapshots": 252,
        "exact_final_head_patches": 28,
        "guarded_matches": 0,
        "unresolved": 0,
        "archive": "publication/clearance-0312/cohort-280.tar.gz",
        "archive_sha256": digest(ROOT / "clearance-0312/cohort-280.tar.gz"),
        "result": "publication/clearance-0312/green-complete.json.gz",
        "result_sha256": digest(ROOT / "clearance-0312/green-complete.json.gz"),
    }
    state["updated_at"] = datetime.now(timezone.utc).isoformat()
    state["claim_status"] = "IN_PROGRESS"
    state["status"] = "IN_PROGRESS"
    path = OUT / "STATE-profile12.json"
    path.write_text(json.dumps(state, indent=2, sort_keys=True) + "\n")
    print(json.dumps({
        "state": str(path),
        "state_sha256": digest(path),
        "full_kernel_profiles": native["completed_full_profiles"],
        "module_count": manifest["checked_module_count"],
        "archive_sha256": manifest["artifact_sha256"],
    }))


if __name__ == "__main__":
    main()
