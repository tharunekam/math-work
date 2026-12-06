"""Check finite masked interval capacities and their translated upper bounds."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

from forward_tables import lookup

HERE = Path(__file__).resolve().parent
PINNED_COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
build = Path(sys.argv[1]).resolve()
prior = Path(sys.argv[2]).resolve()
executable = Path(sys.argv[3]).resolve()
build.mkdir(parents=True, exist_ok=True)

spec = importlib.util.spec_from_file_location("original_stock_helpers", HERE.parent / "extrema" / "check.py")
stock = importlib.util.module_from_spec(spec)
spec.loader.exec_module(stock)
version = subprocess.check_output([str(executable), "--version"], text=True).strip()
assert "4.33.1" in version and PINNED_COMPILER in version
assert executable.is_file()


def native_process(working, log, *arguments):
    """Select the pinned executable directly and preserve the stock diagnostic checks."""
    command = [str(executable), *arguments]
    log.with_suffix(".command").write_text(json.dumps(command) + "\n")
    with log.open("w", encoding="utf-8", newline="\n") as stream:
        result = subprocess.run(
            command, cwd=working, env=os.environ | {"LEAN_PATH": str(working)},
            stdout=stream, stderr=subprocess.STDOUT, timeout=7200,
        )
    output = log.read_text(encoding="utf-8")
    if result.returncode or re.search(r"(?m)\b(?:warning|error):", output):
        raise RuntimeError(f"{log.stem}: exit {result.returncode}\n{output[-6000:]}")


# Source restrictions, the kernel invocation, and the axiom auditor are retained.
# The native executable supplies toolchain selection in place of the elan prefix.
stock.checked_process = native_process
visited = set()


def restore(module):
    if module == "Std" or module in visited:
        return
    relative, expected_blob = stock.BASE[module]
    data = (prior / relative).read_bytes()
    actual_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert actual_blob == expected_blob, module
    destination = build / (module + ".lean")
    destination.write_bytes(data)
    for dependency in stock.imports(destination):
        restore(dependency)
    stock.kernel(build, module)
    visited.add(module)


restore("SpanBounds")
shutil.copyfile(HERE / "MaskCapacity.lean", build / "MaskCapacity.lean")
stock.kernel(build, "MaskCapacity")
core = stock.audit(build, "AuditMaskCapacity", [
    ("MaskCapacity", "FourTermInterval.MaskCapacity." + name)
    for name in ("count_le_on", "sound", "translated", "checked_block", "combine")
])
(build / "mask-capacity-core.json").write_text(json.dumps({
    "source": os.environ["GITHUB_SHA"], "compiler": version, "axioms": core, "exit_status": 0,
}, indent=2) + "\n")

PAGE = 128
PAGES_PER_BANK = 128
PAGES_PER_GROUP = 16
OPTIONS = ["set_option maxHeartbeats 0", "set_option maxRecDepth 65536"]


def compile_module(name, lines):
    source = build / (name + ".lean")
    source.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    stock.kernel(build, name)


def combine(names):
    if len(names) == 1:
        return names[0]
    middle = len(names) // 2
    return f"(MaskCapacity.combine {combine(names[:middle])} {combine(names[middle:])})"


def verify_width(width, reference):
    started = time.monotonic()
    stem = f"MaskCapacity{width:02}"
    namespace = f"FourTermInterval.MaskCapacity.Table{width:02}"
    path = build / (stem + ".bin")
    command = ["node", str(HERE / "mask_certificate.mjs"), str(width), str(path)]
    native_receipt = json.loads(subprocess.check_output(command, encoding="utf-8"))
    assert native_receipt == reference
    data = path.read_bytes()
    assert len(data) == 2 * (1 << width)
    assert hashlib.sha256(data).hexdigest() == reference["certificate_sha256"]
    entries = [data[i] + 256*data[i+1] for i in range(0, len(data), 2)]
    number_pages = len(entries) // PAGE
    assert number_pages * PAGE == len(entries)
    words = []
    for first in range(0, len(entries), PAGE):
        packed = sum(entry << (12*offset) for offset, entry in enumerate(entries[first:first+PAGE]))
        assert all(((packed >> (12*i)) & 4095) == entries[first+i] for i in range(PAGE))
        words.append(hex(packed))

    banks = []
    for first in range(0, number_pages, PAGES_PER_BANK):
        bank = first // PAGES_PER_BANK
        name = f"{stem}Bank{bank:03}"
        entries_here = words[first:first+PAGES_PER_BANK]
        expression = lookup("index", entries_here, first)
        compile_module(name, ["import MaskCapacity", "", f"namespace {namespace}", *OPTIONS, "",
            f"def bank{bank:03} (index : Nat) : Nat :=", "  " + expression, "", f"end {namespace}"])
        banks.append(name)

    data_module = stem + "Data"
    bank_names = [f"bank{i:03} index" for i in range(len(banks))]
    expression = lookup("bankIndex", bank_names)
    data_lines = ["import " + bank for bank in banks] + ["", f"namespace {namespace}", *OPTIONS, "",
        "def page (index : Nat) : Nat :="]
    if len(banks) == 1:
        data_lines.append("  bank000 index")
    else:
        data_lines += [f"  let bankIndex := index / {PAGES_PER_BANK}", "  " + expression]
    data_lines += ["", "def entry (word : Nat) : Nat :=",
        f"  ((page (word / {PAGE})) >>> (12 * (word % {PAGE}))) % 4096", "",
        "def cap (word : Nat) : Nat := entry word % 16",
        "def reason (word : Nat) : Nat := entry word / 16", "",
        f"def approved (word : Nat) : Bool := MaskCapacity.valid {width} cap reason word", "",
        f"end {namespace}"]
    compile_module(data_module, data_lines)

    def prove_group(group):
        first = group * PAGES_PER_GROUP
        stop = min(first + PAGES_PER_GROUP, number_pages)
        name = f"{stem}Group{group:03}"
        lines = ["import " + data_module, "", f"namespace {namespace}", *OPTIONS, ""]
        parts = []
        for page in range(first, stop):
            start = page*PAGE
            part = f"part{page:05}"
            lines += [f"private theorem {part} :",
                f"    ∀ word, {start} ≤ word → word < {start+PAGE} → approved word = true :=",
                f"  MaskCapacity.checked_block (predicate := approved) (start := {start}) (length := {PAGE}) (by decide +kernel)", ""]
            parts.append(part)
        lines += [f"theorem group{group:03} :",
            f"    ∀ word, {first*PAGE} ≤ word → word < {stop*PAGE} → approved word = true :=",
            "  " + combine(parts), "", f"end {namespace}"]
        compile_module(name, lines)
        return name

    group_count = (number_pages + PAGES_PER_GROUP - 1) // PAGES_PER_GROUP
    with ThreadPoolExecutor(max_workers=2) as pool:
        groups = list(pool.map(prove_group, range(group_count)))
    root = stem + "Complete"
    group_names = [f"group{i:03}" for i in range(group_count)]
    compile_module(root, ["import " + group for group in groups] + [
        "", f"namespace {namespace}", *OPTIONS, "",
        "theorem checked :",
        f"    ∀ word, word < 2^{width} → approved word = true := by",
        "  intro word range",
        "  exact " + combine(group_names) + " word (Nat.zero_le word) range", "",
        f"theorem upper (word : Nat) (range : word < 2^{width})",
        f"    (selection : Nat → Bool) (free : Free selection {width})",
        f"    (supported : ∀ point < {width}, selection point = true → word.testBit point = true) :",
        f"    count selection 0 {width} ≤ cap word :=",
        "  MaskCapacity.sound (cap := cap) (reason := reason) checked word range selection free supported", "",
        "theorem interval_upper {board start word : Nat}",
        f"    (range : word < 2^{width}) {{selection : Nat → Bool}} (free : Free selection board)",
        f"    (inside : start+{width} ≤ board)",
        f"    (supported : ∀ point < {width}, selection (start+point) = true → word.testBit point = true) :",
        f"    count selection start {width} ≤ cap word :=",
        "  MaskCapacity.translated (cap := cap) (reason := reason) checked range free inside supported", "", f"end {namespace}"])
    exports = stock.audit(build, "Audit" + stem, [(root, namespace + "." + name)
        for name in ("checked", "upper", "interval_upper")])
    receipt = {
        "worker": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
        "compiler": version, "native_command": command, "table": reference,
        "checked_pages": number_pages, "groups": group_count, "axioms": exports,
        "seconds": time.monotonic() - started, "exit_status": 0,
        "sources": {source.name: hashlib.sha256(source.read_bytes()).hexdigest()
                    for source in sorted(build.glob(stem + "*.lean"))},
    }
    (build / (stem + ".receipt.json")).write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({k: v for k, v in receipt.items() if k != "sources"}), flush=True)


references = json.loads((HERE / "mask-capacity-tables.json").read_bytes())["tables"]
requested = list(map(int, sys.argv[4:]))
assert requested and len(requested) == len(set(requested))
for width in requested:
    reference, = [row for row in references if row["width"] == width]
    verify_width(width, reference)
