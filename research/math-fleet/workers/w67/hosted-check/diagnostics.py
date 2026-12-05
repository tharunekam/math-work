"""Print the first Lean errors with their original command and preserve them as JSON."""
import argparse
import json
from pathlib import Path


def diagnostics(directory):
    records = []
    for exit_file in sorted(directory.glob("*.exit")):
        status = int(exit_file.read_text().strip())
        if status == 0:
            continue
        label = exit_file.stem
        messages = []
        for ext in ("stdout", "stderr"):
            log = exit_file.with_suffix("." + ext)
            if not log.is_file():
                continue
            for line in log.read_text(errors="replace").splitlines():
                try:
                    record = json.loads(line)
                except ValueError:
                    messages.append(line)
                else:
                    if isinstance(record, dict) and record.get("severity") in {"error", "warning"}:
                        messages.append(record)
        command = exit_file.with_suffix(".command.json")
        records.append({"label": label, "exit": status, "messages": messages[:12],
                        "command": json.loads(command.read_text()) if command.exists() else None})
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    rows = diagnostics(args.directory)
    value = json.dumps(rows, indent=2, ensure_ascii=False)
    if args.out:
        args.out.write_text(value + "\n")
    print(value[:40000])
