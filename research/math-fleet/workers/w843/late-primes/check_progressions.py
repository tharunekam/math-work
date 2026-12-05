"""Compile the local-obstruction modules in dependency order and audit their exact axioms."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def main():
    src, report = (Path(x).resolve() for x in sys.argv[1:])
    report.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join((str(report), env.get("LEAN_PATH", "")))
    modules = {
        "SharpGap71": ("Fleet687.SharpGap71", ["two_old_survivors", "all_after_71"]),
        "TailMatching": ("Fleet687.Tail", ["cover_iff_rainbow", "maximum_coverage", "three_span"]),
        "ProgressionTail": ("Fleet687.Progression", ["at_most_two", "covered_progression_bound",
            "no_cover_of_progressions", "Y_lt_of_noncover", "no_cover_iff_last_prime_split"]),
        "LocalGap": ("Fleet687.Progression", ["next_survivor", "all_modEq_of_local",
            "no_cover_iff_local_split", "covered_iff_at_most_one_old_survivor", "next_prime_bound"]),
        "FourTimesPrime": ("Fleet687.Progression", ["next_survivor_toward", "survivor_difference_dvd",
            "survivor_pair_at_four_times", "next_prime_bound_four_times"]),
        "WheelComponent": ("Fleet687.Progression", ["survivor_diameter_of_block", "survivor_diameter_six_times",
            "next_prime_bound_six_times"]),
        "PacketTransfer": ("Fleet687.Progression", ["affine_row_surjective", "translate_sieve_packet", "next_prime_bound_of_packet"]),
        "WheelBounds": ("Fleet687.Progression", ["wheel_block_in_sieve", "next_prime_bound_of_wheel",
            "width_three", "width_four", "next_prime_bound_eight_times", "next_prime_bound_ten_times"]),
    }
    for name, (namespace, theorems) in modules.items():
        source, artifact = src / (name+".lean"), report / (name+".olean")
        data = source.read_bytes()
        if re.search(rb"\b(sorry|admit|axiom|sorryAx|native_decide)\b", data):
            raise ValueError("unexpected source declaration: "+name)
        cmd = ["lean", "-j1", "--root="+str(src), "-o", str(artifact), str(source)]
        result = subprocess.run(cmd, env=env, text=True, capture_output=True)
        record = {"source":sha256(data).hexdigest(), "command":cmd, "exit":result.returncode,
            "stdout":result.stdout, "stderr":result.stderr, "axioms":{}}
        dest = report / (name+".json")
        dest.write_text(json.dumps(record,indent=2)+"\n")
        print(name, "exit", result.returncode, result.stdout, result.stderr, flush=True)
        if result.returncode or result.stderr or "sorryAx" in result.stdout:
            raise ValueError("module failed: "+name)
        for theorem in theorems:
            full=namespace+"."+theorem
            pat=r"^'"+re.escape(full)+r"' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])$"
            hits=re.findall(pat,result.stdout,re.M)
            if len(hits)!=1: raise ValueError("missing axiom report: "+full)
            axioms={a.strip() for a in hits[0].split(",") if a.strip()}
            if not axioms <= {"propext","Classical.choice","Quot.sound"}:raise ValueError("unexpected axiom: "+full)
            record["axioms"][full]=sorted(axioms)
        record["olean"]=sha256(artifact.read_bytes()).hexdigest()
        dest.write_text(json.dumps(record,indent=2)+"\n")


if __name__=="__main__":
    main()
