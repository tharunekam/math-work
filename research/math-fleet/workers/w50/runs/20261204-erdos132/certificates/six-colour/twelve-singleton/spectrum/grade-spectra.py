"""Replay the 123-card source binding, then verify the four exact frequency spectra."""
from pathlib import Path
import runpy
import shutil

source = Path(__file__).resolve().parent
context = runpy.run_path(str(source.parent / "grade-singleton.py"))
files = sorted(source.glob("TwelveSpectrum*.lean"))
assert len(files) == 32
for file in files:
    shutil.copyfile(file, context["build"] / file.name)
stage = context["stage"]
stage(["TwelveSpectrumCore"])
stage([f"TwelveSpectrum{i:02d}" for i in range(30)])
stage(["TwelveSpectrumExact"])
