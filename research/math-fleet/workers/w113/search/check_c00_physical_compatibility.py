"""Rebuild an independently published complete physical corpus using the C00 generator's source."""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile

BASELINE_COMMIT = "cde134f312bcbf43575592edadc5cd3a55941021"
BASELINE_PATH = "research/math-fleet/workers/w113/release/physical/C08/manifest.json"
C08_ARCHIVE = "1894a62592c1fae1bdffe942f0e14b2d95438fec248aa54724e63a968a505818"


def rebind(text, replacements):
    for original, reference in replacements:
        if original not in text:
            raise ValueError("the pinned production source template has changed: "+original)
        text = text.replace(original, reference)
    return text


def run(worker, archive, receipt, output, tools=None, driver=None, scratch=None):
    driver = driver or worker / "release/reproduce-C00.py"
    source = driver.read_text()
    before, sep, after = source.partition("def restore(")
    parser, end, caller = after.partition("\ndef main")
    head = rebind(before, [("PARENT=PREFIX+'.H1.R1'", "PARENT=PREFIX+'.H3.R1'")])
    parser = rebind(parser, [("get('cell')==0", "get('cell')==8"), ("['C00']", "['C08']"),
                             ("C00", "C08"), ("H1Cell00", "H1Cell08"), ("roots 0 true", "roots 8 true"),
                             ("SolvesCell 0", "SolvesCell 8"), ("transfer 0 true", "transfer 8 true")])
    caller = rebind(caller, [("VEGA_REGION='0'", "VEGA_REGION='8'"), ("'),'0',", "'),'8',"),
                             ("C00-physical-audit", "C08-physical-audit"), ("man['region']==0", "man['region']==8")])
    namespace = {"__name__": "reference_c08"}
    exec(compile(head + sep + parser + end + caller, str(driver), "exec"), namespace)
    with tempfile.TemporaryDirectory(dir=scratch, prefix="w113-c08-regression-") as directory:
        final = namespace["main"](worker, archive, receipt, Path(directory)/"packet", tools, scratch)
    if (final["public_archive_sha256"], final["public_file_count"], final["physical_leaf_certificates"]) != (C08_ARCHIVE, 156, 3134):
        raise ValueError("C08 reference archive differs")
    report = {"generator_sha256": hashlib.sha256(driver.read_bytes()).hexdigest(), "reference_commit": BASELINE_COMMIT,
              "reference_path": BASELINE_PATH, "reference_archive_sha256": C08_ARCHIVE, "actual": final,
              "control": "cell identifier and matching public registration only are rebound; physical generation and audit are unchanged"}
    output.write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["worker", "archive", "receipt", "output"]:
        parser.add_argument("--"+name, type=Path, required=True)
    for name in ["tools", "driver", "scratch"]:
        parser.add_argument("--"+name, type=Path)
    run(**vars(parser.parse_args()))
