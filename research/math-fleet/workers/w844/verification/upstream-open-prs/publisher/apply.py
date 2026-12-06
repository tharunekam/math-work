"""Show the verified upstream closure for two retired publication handoffs."""
import json
from pathlib import Path


if __name__ == "__main__":
    packet = json.loads(Path(__file__).with_name("ready.json").read_text())
    for entry in packet["entries"]:
        print(f'#{entry["number"]}: {packet["status"]} on {packet["upstream_commit"]}')
        for source in entry["registered_reduction_and_children"]:
            print(f'  {source["sha"]}  {source["path"]}')
