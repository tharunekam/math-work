"""Cross-check every optimized conductor input against the original factor and unit model."""
import json
import sys
from importlib.util import module_from_spec, spec_from_file_location
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.set_int_max_str_digits(0)

def read(name):
    return json.loads((HERE / name).read_text())

def module(name, filename):
    spec = spec_from_file_location(name, HERE / filename)
    obj = module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

def main():
    base = module("dual_conductor", "conductor-wildcards.py")
    quota = module("dual_quota", "verify-period-quotas.py")
    window = module("dual_window", "verify-conductor-window.py")
    blocks = module("dual_blocks", "verify-conductor-partitions.py")
    primality = module("dual_prime", "check-pocklington.py")
    basis = read("weight11-residue-partitions.json")
    extras = read("weight11-extra-prime-factors.json")
    domains = read("weight11-extended-input.json")
    windows = read("weight11-extended-covers.json")["windows"]
    goals = read("weight11-hard-sector-input.json")
    prime = primality.verifier({**basis["prime_certificates"], **extras["additional_certificates"]})
    catalog, census, groups, _ = blocks.setup(basis, HERE / basis["base_quota"], base, quota, window)
    checked = set()
    for packet in windows:
        parity = packet["parity"]
        if packet["prefix"] <= 4608:
            continue
        explicit, unknown = {}, {}
        for i in domains[parity]["group_ids"]:
            g = catalog["groups"][i]
            lower = g["cutoff"] + 1
            partition = groups[0, i]
            remaining = int(partition["free"]) * prod(int(b["part"]) for b in partition["blocks"])
            found = [int(g["remaining_prime"])] if "remaining_prime" in g else []
            for p in (0, 1):
                for item in groups[p, i]["blocks"]:
                    if item["proof"] in ("pocklington", "prime-by-lower-bound"):
                        found.append(int(item["display"]))
            for value in extras["group_factors"].get(str(i), []):
                value = int(value)
                assert prime(value)
                found.append(value)
            for value in packet["inferred"].get(str(i), []):
                value = int(value)
                assert value > 1 and (value < lower**2 or prime(value))
                found.append(value)
            explicit[i] = list(g["factors"])
            for value in dict.fromkeys(found):
                assert remaining % value == 0
                explicit[i].append(value)
                while remaining % value == 0:
                    remaining //= value
            unknown[i] = quota.product_bound(remaining, lower)
        for m in domains[parity]["conductors"]:
            key = f"{parity}-{m}"
            ids = catalog["cases"][str(m)]["groups"]
            model = goals[key]
            columns = list(census[str(m)]["ps"])
            for i in ids:
                columns.extend(explicit[i])
            assert model["M"] == m and model["p"] == parity
            assert list(map(int, model["ps"])) == columns
            assert model["w"] == sum(unknown[i] for i in ids)
            checked.add(key)
    assert checked == set(goals)
    print(f"{len(checked)} exact conductor/parity models match the original prime and cofactor checker")

if __name__ == "__main__":
    main()
