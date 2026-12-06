"""Staging, compilation, and balanced joins shared by the two masked-partition checkers."""
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parent/"census"
sys.path.insert(0,str(CENSUS))
from accepted_capacities import restore_capacities
from native_project import configure
from rank20_kernel import restore_twenty


def prepare(build, prior, lean, root, namespace, extra_namespace=""):
    stock, version, restore = configure(build, prior, lean)
    caps = restore_capacities(build, version)["capacities"]
    sources = [HERE,CENSUS] + [HERE.parent/p for p in ("lean","forest","unit","extrema","affine","joins","halves")]
    staged = set()

    def copy(name):
        if name in staged or name in stock.BASE or name == "Std":
            return
        staged.add(name)
        origin = next(p for folder in sources if (p := folder/(name+".lean")).is_file())
        shutil.copyfile(origin,build/origin.name)
        for dep in stock.imports(origin):
            copy(dep)

    copy(root)
    restore(root)
    small = restore_twenty(build,version)

    def emit(name, imports, lines):
        open_modules = "open Erdos142Interval90.MaskedPartition Erdos142Interval90.LongCapacity Erdos142Interval90.Boundary"
        if extra_namespace:
            open_modules += " " + extra_namespace
        header = ["import "+mod for mod in imports] + ["","namespace "+namespace,
            "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped FourTermInterval.GroupedMask",
            open_modules,"set_option maxRecDepth 65536","set_option maxHeartbeats 0",""]
        (build/(name+".lean")).write_text("\n".join(header+lines+["end "+namespace,""]),
                                         encoding="utf-8",newline="\n")
        stock.kernel(build,name)

    return stock, version, caps, small, emit


def fold(values, combine):
    if len(values) == 1:
        return values[0]
    mid = len(values)//2
    return combine(fold(values[:mid],combine),fold(values[mid:],combine))
