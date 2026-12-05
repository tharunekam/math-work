"""Check the two arbitrary-width packet constructions in the canonical Mathlib environment."""
import os
from pathlib import Path
import runpy
import shutil
import sys


def main():
    late, report = (Path(arg).resolve() for arg in sys.argv[1:])
    source, objects = report/"sources", report/"objects"
    for target in [report, source, objects]:
        target.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join((str(objects), env.get("LEAN_PATH", "")))
    compile_module = runpy.run_path(str(late/"admissible-transfer"/"check.py"))["compile_module"]
    dependencies = ["TailMatching","ProgressionTail","LocalGap","FourTimesPrime","WheelComponent","PacketTransfer"]
    expected = {
        "UniversalPacket": ["odd_packet","next_prime_bound_odd_packet","next_prime_bound_exponential","next_prime_bound_gap_quotient"],
        "CenteredPacket": ["centered_packet","next_prime_bound_centered"],
        "PowerPacket": ["power_packet"],
        "PowerPacketBounds": ["next_prime_bound_power_packets"],
    }
    for name in dependencies + list(expected):
        shutil.copyfile(late/(name+".lean"), source/(name+".lean"))
        declarations = ["Fleet687.Progression."+item for item in expected.get(name, [])]
        compile_module(name, source, objects, report, env, declarations)


if __name__ == "__main__":
    main()
