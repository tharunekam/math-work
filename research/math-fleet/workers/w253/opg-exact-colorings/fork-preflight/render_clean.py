"""Generate the public-fork replay for one verified W253 candidate."""
import argparse
import re
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("fork-head", "canonical-base", "proof-blob", "proof-sha256"):
        parser.add_argument("--" + key, required=True)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    template = Path(__file__).with_name("clean-public.yaml.in").read_text()
    for key in ("fork_head", "canonical_base", "proof_blob", "proof_sha256"):
        value = getattr(args, key)
        width = 64 if key == "proof_sha256" else 40
        if not re.fullmatch(f"[0-9a-f]{{{width}}}", value):
            parser.error(f"{key} must be a full {width}-digit lowercase digest")
        marker = "__" + key.upper() + "__"
        if marker not in template:
            raise ValueError(f"missing workflow field {marker}")
        template = template.replace(marker, value)
    args.output.write_text(template)


if __name__ == "__main__":
    main()
