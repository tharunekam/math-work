"""Derive the four-row driver and shared chunk renderer from the pinned two-row sources."""

import hashlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "two-row"


def read_pinned(path, allowed):
    raw = path.read_bytes()
    actual = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
    if actual not in allowed:
        raise ValueError(f"unexpected source blob {path.name}: {actual}")
    return raw.decode()


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"missing or repeated boundary: {old}")
    return source.replace(old, new)


def main():
    # The two allowed revisions differ only in the discarded final, two-row witness proof.
    generator = read_pinned(BASE / "build.mjs", {
        "d8e7f147b26e76adad54ccd4f05831220af4f89f",
        "771a41c660d503df73850b2334c7e872f506700e",
    })
    start = "function makeCoverModules("
    stop = "const [side, output] = process.argv.slice(2);"
    if generator.count(start) != 1 or generator.count(stop) != 1:
        raise ValueError("unexpected renderer boundaries")
    renderer = generator[generator.index(start):generator.index(stop)]
    (HERE / "render.mjs").write_text("export " + renderer)
    read_pinned(BASE / "FiniteRowCover.lean", {"7e7df6025b540bb5770193c8dc5b19ea98362c4b"})
    read_pinned(HERE / "FourRowCover.lean", {"d612c9f6fbd27b368e520a70b817268d27641197"})
    driver = read_pinned(BASE / "check.py", {"6d9c818c5983591ffeb7790962875228b86971d1"})
    driver = replace_once(driver, '"WitnessLower", "FiniteRowCover", manifest["data"]',
                          '"WitnessLower", "FiniteRowCover", "FourRowCover", manifest["data"]')
    original = '    shutil.copyfile(PACKET / "FiniteRowCover.lean", results / "FiniteRowCover.lean")'
    inputs = ('    shutil.copyfile(PACKET.parent / "two-row/FiniteRowCover.lean", results / "FiniteRowCover.lean")\n'
              '    shutil.copyfile(PACKET / "FourRowCover.lean", results / "FourRowCover.lean")')
    driver = replace_once(driver, original, inputs)
    driver = replace_once(driver, "first two Catalan rows excluded", "first four Catalan rows excluded")
    (HERE / "check.py").write_text(driver)


if __name__ == "__main__":
    main()
