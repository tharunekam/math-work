"""Use the stock source gate and axiom auditor with the pinned native compiler."""
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess


def configure(build, prior, executable):
    here = Path(__file__).resolve().parent
    spec = importlib.util.spec_from_file_location("w382_stock_checker", here.parent / "extrema" / "check.py")
    stock = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(stock)
    version = subprocess.check_output([str(executable), "--version"], encoding="utf-8").strip()
    assert "4.33.1" in version and stock.COMPILER in version
    build.mkdir(parents=True, exist_ok=True)

    def process(working, log, *arguments):
        command = [str(executable), *arguments]
        log.with_suffix(".command").write_text(json.dumps(command) + "\n", encoding="utf-8")
        with log.open("w", encoding="utf-8", newline="\n") as stream:
            result = subprocess.run(command, cwd=working, env=os.environ | {"LEAN_PATH": str(working)},
                                    stdout=stream, stderr=subprocess.STDOUT, timeout=7200)
        output = log.read_text(encoding="utf-8")
        if result.returncode or re.search(r"(?m)\b(?:warning|error):", output):
            raise RuntimeError(f"{log.stem}: exit {result.returncode}\n{output[-6000:]}")

    stock.checked_process = process
    checked = set()

    def restore(module):
        if module == "Std" or module in checked:
            return
        destination = build / (module + ".lean")
        if module in stock.BASE:
            original, content = stock.pinned_input(module, prior)
            if destination.is_file():
                current = destination.read_bytes()
                assert current == original or current == content, module
                if current != content:
                    destination.write_bytes(content)
            else:
                destination.write_bytes(content)
        elif not destination.is_file():
            shutil.copyfile(here / (module + ".lean"), destination)
        for dependency in stock.imports(destination):
            restore(dependency)
        stock.kernel(build, module)
        checked.add(module)

    return stock, version, restore
