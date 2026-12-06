"""Replay both higher-Vega scalar bounds using the original authenticated Lean runtime."""
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "vega-uniform"))
import check_registered_ray as rt


def main():
    output = rt.ROOT / "higher-triangle-kernel"
    output.mkdir()
    req = json.loads((HERE / "scalar-kernel-request.json").read_bytes())
    runtime = rt.module("original_runtime", rt.ROOT / "evidence" / rt.WORKER / "release/final/integrated.py")
    native = rt.module("original_compiler", rt.ROOT / "evidence" / rt.WORKER / "notes/vega-deletions/frontier/check_frontier.py")
    native.OUT = output
    loader_path = rt.SOURCE / "checks/native-runtime-preservation/restore_verified_runtime.py"
    assert native.sha(loader_path) == "ada8b001dcb0a9ec00e4f39b109b3f9818fc7506b121ee7da47334d5b6ad87de"
    assert runtime.MATHLIB == rt.MATHLIB == "0df444a360eaa60ab8c11dca51a86af692955474"
    assert runtime.FORMAL_REV == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    loader = rt.module("retained_native_environment", loader_path)
    env = loader.restore_verified_runtime(native,runtime)
    replay = json.loads((output / "runtime.json").read_bytes())
    assert replay["zip"] == 15933753073
    assert replay["sha256"] == "d2bb5834413013e29001e69429c475f711c2324305cb26e04ce55ed968d21b11"
    for tool, result in [("verify_higher_vega_weight_triangle.py","higher-vega-weight-triangle.json"),
                         ("verify_sharp_triangle_rule.py","sharp-triangle-rule.json")]:
        full = subprocess.check_output([sys.executable, "-S", str(HERE / tool)])
        assert full == (HERE / result).read_bytes()
        (output / result).write_bytes(full)
    modules = {}
    assert req["modules"] == ["HigherVegaWeightTriangle", "HigherVegaWeightTriangleSharp"]
    for name in req["modules"]:
        source = HERE / (name + ".lean")
        raw = source.read_text()
        assert native.sha(source) == req["sha256"][name]
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b",raw)
        targets = re.findall(r"^#print axioms ([\w.]+)$",raw,re.M)
        assert len(targets) >= 3
        shutil.copyfile(source, rt.FORMAL / source.name)
        shutil.copyfile(source, output / source.name)
        modules[name] = native.compile_module(env,name,targets)
        shutil.copyfile(rt.FORMAL / (name+".olean"), output / (name+".olean"))
    assert len(modules) == 2
    (output / "verdict.json").write_text(json.dumps({"runtime":replay,"modules":modules},indent=2,sort_keys=True)+"\n")
    print("VERIFIED",list(modules),flush=True)


if __name__ == "__main__":
    main()
